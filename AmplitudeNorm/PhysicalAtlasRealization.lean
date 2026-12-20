import AmplitudeNorm.DensityCompiler
import AmplitudeNorm.PhysicalCompilerWord

/-! Selecting actual forward gadgets for the algebraically rescaled atlas.
The input sector relation is a physical invariant-sector restriction, not an
assumed compiler. Only the already explicit upstream projective density is used. -/
noncomputable section
namespace AmplitudeNorm.PhysicalAtlasRealization
open scoped MatrixGroups
open PhysicalCompilerWord ProjectiveWords

 theorem finite_realization {G : Library} {k n t : ℕ}
    (embed : Matrix (Bits k) (Option (Fin n)) ℂ)
    (S : Set (GL (Option (Fin n)) ℂ))
    (hphysical : ∀ B ∈ S, ∃ T : Gadget G k k, ∃ ν : ℂ,
      ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧ T.matrix * embed = ν • (embed * B.val))
    (A : Fin t → GL (Option (Fin n)) ℂ)
    (hsource : ∀ i, ∃ B ∈ S, ∃ c : ℂ,
      c ≠ 0 ∧ IsAlgebraic ℚ c ∧ c • B.val = (A i).val) :
    ∃ letters : Fin t → Gadget G k k, ∃ μ : Fin t → ℂ,
      (∀ i, μ i ≠ 0) ∧ (∀ i, IsAlgebraic ℚ (μ i)) ∧
      (∀ i, (letters i).matrix * embed = μ i • (embed * (A i).val)) := by
  have hone (i : Fin t) : ∃ T : Gadget G k k, ∃ μ : ℂ,
      μ ≠ 0 ∧ IsAlgebraic ℚ μ ∧ T.matrix * embed = μ • (embed * (A i).val) := by
    obtain ⟨B, hB, c, hc, hcalg, hA⟩ := hsource i
    obtain ⟨T, ν, hν, hνalg, he⟩ := hphysical B hB
    refine ⟨T, ν / c, div_ne_zero hν hc, (by simpa only [div_eq_mul_inv] using hνalg.mul hcalg.inv), ?_⟩
    rw [← hA, Matrix.mul_smul, smul_smul, div_mul_cancel₀ _ hc]
    exact he
  choose letters μ hμ ha he using hone
  exact ⟨letters, μ, hμ, ha, he⟩


theorem word_toLp {n t : ℕ} (A : Fin t → GL (Option (Fin n)) ℂ)
    (w : List (Fin t)) (x : Fin n → ℂ) :
    ContractingWords.word (fun i (z : EuclideanSpace ℂ (Fin n)) =>
      WithLp.toLp 2 (action (A i).val z.ofLp)) w (WithLp.toLp 2 x) =
      WithLp.toLp 2 (ContractingWords.word (fun i => action (A i).val) w x) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [ContractingWords.word, ih, WithLp.ofLp_toLp]

/-- Density supplies the actual alphabet and machine. The output is a genuine
forward gadget with nonzero algebraic scalar and chart-vector error. -/
theorem physical_compiler {G : Library} {k n u : ℕ}
    (embed : Matrix (Bits k) (Option (Fin n)) ℂ)
    (S : Set (GL (Option (Fin n)) ℂ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin n)) ℂ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (hphysical : ∀ B ∈ S, ∃ T : Gadget G k k, ∃ ν : ℂ,
      ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧ T.matrix * embed = ν • (embed * B.val))
    (seed : Fin u → Fin n → ℂ) (hseed : ∀ r j, IsAlgebraic ℚ (seed r j)) :
    ∃ R : ℚ, 0 < R ∧ ∃ t : ℕ, ∃ letters : Fin t → Gadget G k k,
      ∃ f : Fin u → ℕ → List ℕ,
      (∀ r, PlanarHom.Complexity.FP PlanarHom.Complexity.BitEncoding.unaryNat
        PlanarHom.Complexity.BitEncoding.nat.list (f r)) ∧
      (∀ r d, ∃ w : List (Fin t), ∃ lam : ℂ, ∃ z : Fin n → ℂ,
        f r d = w.map Fin.val ∧ w.length = d ∧ lam ≠ 0 ∧ IsAlgebraic ℚ lam ∧
        (compile letters w).matrix.mulVec (embed.mulVec (Pi.single none 1)) =
          lam • embed.mulVec (chart z) ∧
        ‖(WithLp.toLp 2 (chart z) : EuclideanSpace ℂ (Option (Fin n))) -
          WithLp.toLp 2 (chart (seed r))‖ ≤ (R : ℝ) * (1 / 3 : ℝ)^d) := by
  obtain ⟨R, hR, t, A, f, hsource, hden, hinv, hfp, herr⟩ :=
    DensityCompiler.from_projective_SL_with_atlas S halg hdense seed hseed
  obtain ⟨letters, μ, hμ, hμalg, hsector⟩ := finite_realization embed S hphysical A hsource
  have hA : ∀ i j l, IsAlgebraic ℚ ((A i).val j l) := by
    intro i j l
    obtain ⟨B, hB, c, hc, hca, he⟩ := hsource i
    rw [← he]
    exact hca.mul (halg B hB j l)
  let B' : Set (Fin n → ℂ) := {x | ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n))‖ ≤ 3 * (R : ℝ)}
  have hz : (0 : Fin n → ℂ) ∈ B' := by
    have hRr : (0 : ℝ) < R := by exact_mod_cast hR
    change ‖(WithLp.toLp 2 (0 : Fin n → ℂ) : EuclideanSpace ℂ (Fin n))‖ ≤ _
    simpa using (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 3) hRr))
  have hi : ∀ i x, x ∈ B' → action (A i).val x ∈ B' := by
    intro i x hx
    exact hinv i (WithLp.toLp 2 x) hx
  refine ⟨R, hR, t, letters, f, hfp, ?_⟩
  intro r d
  obtain ⟨w, hw, hlen, he⟩ := herr r d
  let lam := (w.map μ).prod * ContractingWords.scalarProduct
    (fun i => action (A i).val) (fun i => denominator (A i).val) w 0
  let z := ContractingWords.word (fun i => action (A i).val) w 0
  refine ⟨w, lam, z, hw, hlen, physical_scalar_ne_zero _ μ hμ hz hi hden w,
    (normalization_product_algebraic μ hμalg w).mul
      (variable_scalar_algebraic _ hA hz hi hden w),
    physical_output letters embed _ μ hsector hz hi hden w, ?_⟩
  rw [chart_euclidean_distance]
  have ht := word_toLp A w (0 : Fin n → ℂ)
  simp only [WithLp.toLp_zero] at ht
  rw [ht] at he
  exact he

end AmplitudeNorm.PhysicalAtlasRealization
