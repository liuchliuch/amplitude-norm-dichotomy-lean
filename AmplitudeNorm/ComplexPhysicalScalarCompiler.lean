import AmplitudeNorm.DensityCompiler
import AmplitudeNorm.PhysicalCompilerWord
import AmplitudeNorm.CompilerScalarBounds
import AmplitudeNorm.CompilerScalarField
import AmplitudeNorm.RealCompilerScalarBounds

/-! Selecting actual forward gadgets for the algebraically rescaled atlas.
The input sector relation is a physical invariant-sector restriction, not an
assumed compiler. Only the already explicit upstream projective density is used. -/
noncomputable section
namespace AmplitudeNorm.ComplexPhysicalScalarCompiler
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
theorem physical_scalar_compiler {G : Library} {k n u : ℕ}
    (embed : Matrix (Bits k) (Option (Fin n)) ℂ)
    (S : Set (GL (Option (Fin n)) ℂ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin n)) ℂ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (hphysical : ∀ B ∈ S, ∃ T : Gadget G k k, ∃ ν : ℂ,
      ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧ T.matrix * embed = ν • (embed * B.val))
    (seed : Fin u → Fin n → ℂ) (hseed : ∀ r j, IsAlgebraic ℚ (seed r j))
    (scale : Fin u → ℂ) (hscale : ∀ r, IsAlgebraic ℚ (scale r)) (hscale_ne : ∀ r, scale r ≠ 0) :
    ∃ R : ℚ, 0 < R ∧ ∃ t : ℕ, ∃ letters : Fin t → Gadget G k k,
      ∃ f : Fin u → ℕ → List ℕ, ∃ approx : Fin u → List ℕ × ℕ → ℚ,
      ∃ F : AlgebraicDataField, ∃ eval : Fin u → List ℕ → F.fixedField,
      ∃ logBound : Fin u → ℝ, (∀ r, 0 ≤ logBound r) ∧
      (∀ r, PlanarHom.Complexity.FP PlanarHom.Complexity.BitEncoding.unaryNat
        PlanarHom.Complexity.BitEncoding.nat.list (f r)) ∧
      (∀ r, PlanarHom.Complexity.FP
        (PlanarHom.Complexity.BitEncoding.nat.list.prod PlanarHom.Complexity.BitEncoding.unaryNat)
        PlanarHom.Complexity.BitEncoding.rat (approx r)) ∧
      (∀ r, PlanarHom.Complexity.FP PlanarHom.Complexity.BitEncoding.nat.list F.fieldEncoding (eval r)) ∧
      (∀ r d, ∃ w : List (Fin t), ∃ lam : ℂ, ∃ z : Fin n → ℂ,
        f r d = w.map Fin.val ∧ w.length = d ∧ lam ≠ 0 ∧ IsAlgebraic ℚ lam ∧
        (compile letters w).matrix.mulVec (embed.mulVec (Pi.single none 1)) =
          lam • embed.mulVec (chart z) ∧
        ‖(WithLp.toLp 2 (chart z) : EuclideanSpace ℂ (Option (Fin n))) -
          WithLp.toLp 2 (chart (seed r))‖ ≤ (R : ℝ) * (1 / 3 : ℝ)^d ∧
        |Real.log ‖scale r * lam‖| ≤ logBound r * (d+1) ∧
        ((eval r (f r d) : F.fixedField) : ℂ) = scale r * lam ∧
        ∀ p, |(approx r (f r d,p) : ℝ) - ‖scale r * lam‖| ≤ ‖scale r * lam‖ / (2 : ℝ)^p) := by
  obtain ⟨R, hR, t, A, f, hsource, hden, hinv, hfp, herr⟩ :=
    DensityCompiler.from_projective_SL_with_atlas S halg hdense seed hseed
  obtain ⟨letters, μ, hμ, hμalg, hsector⟩ := finite_realization embed S hphysical A hsource
  have hA : ∀ i j l, IsAlgebraic ℚ ((A i).val j l) := by
    intro i j l
    obtain ⟨B, hB, c, hc, hca, he⟩ := hsource i
    rw [← he]
    exact hca.mul (halg B hB j l)
  have hC : ∀ i j l, IsAlgebraic ℚ ((μ i • (A i).val) j l) :=
    fun i j l => (hμalg i).mul (hA i j l)
  obtain ⟨approx, haFP, haerr⟩ := CompilerScalarField.exists_modulus_evaluator
    (fun i => μ i • (A i).val) hC scale hscale
  obtain ⟨F, eval, heFP, heval⟩ := CompilerScalarField.exists_evaluator
    (fun i => μ i • (A i).val) hC scale hscale
  let B' : Set (Fin n → ℂ) := {x | ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n))‖ ≤ 3 * (R : ℝ)}
  have hz : (0 : Fin n → ℂ) ∈ B' := by
    have hRr : (0 : ℝ) < R := by exact_mod_cast hR
    change ‖(WithLp.toLp 2 (0 : Fin n → ℂ) : EuclideanSpace ℂ (Fin n))‖ ≤ _
    simpa using (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 3) hRr))
  have hi : ∀ i x, x ∈ B' → action (A i).val x ∈ B' := by
    intro i x hx
    exact hinv i (WithLp.toLp 2 x) hx
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨lo, upper, hlo, hu, hb⟩ := CompilerScalarBounds.physical_scalar_bounds
    (fun i => (A i).val) μ hμ (show 0 ≤ 3 * (R : ℝ) by positivity) hden hi
  let logBound : Fin u → ℝ := fun r => |Real.log ‖scale r‖| + |Real.log lo| + |Real.log (upper+1)|
  have hlog0 : ∀ r, 0 ≤ logBound r := fun r => by dsimp [logBound]; positivity
  have hlog : ∀ r (w : List (Fin t)),
      |Real.log ‖scale r * ((w.map μ).prod * ContractingWords.scalarProduct
        (fun i => action (A i).val) (fun i => denominator (A i).val) w 0)‖| ≤ logBound r * (w.length+1) := by
    intro r w
    exact RealCompilerScalarBounds.scaled_log_modulus_bound (hscale_ne r) hlo
      (show 0 < upper+1 by linarith) (hb w).1
      ((hb w).2.trans (pow_le_pow_left₀ hu (by linarith) w.length))
  refine ⟨R, hR, t, letters, f, approx, F, eval, logBound, hlog0, hfp, haFP, heFP, ?_⟩
  intro r d
  obtain ⟨w, hw, hlen, he⟩ := herr r d
  let lam := (w.map μ).prod * ContractingWords.scalarProduct
    (fun i => action (A i).val) (fun i => denominator (A i).val) w 0
  let z := ContractingWords.word (fun i => action (A i).val) w 0
  refine ⟨w, lam, z, hw, hlen, physical_scalar_ne_zero _ μ hμ hz hi hden w,
    (normalization_product_algebraic μ hμalg w).mul
      (variable_scalar_algebraic _ hA hz hi hden w),
    physical_output letters embed _ μ hsector hz hi hden w, ?_, ?_, ?_, ?_⟩
  · rw [chart_euclidean_distance]
    have ht := word_toLp A w (0 : Fin n → ℂ)
    simp only [WithLp.toLp_zero] at ht
    rw [ht] at he
    exact he
  · simpa only [hlen] using hlog r w
  · rw [hw, heval]
    have hev := CompilerScalarBounds.physical_scalar_entry (fun i => (A i).val) μ hz hi hden w
    change ProjectiveWords.matrixWord (fun i => μ i • (A i).val) w none none = lam at hev
    rw [hev]
  · intro p
    have ha := haerr r w p
    have hev := CompilerScalarBounds.physical_scalar_entry (fun i => (A i).val) μ hz hi hden w
    change ProjectiveWords.matrixWord (fun i => μ i • (A i).val) w none none = lam at hev
    rw [hev] at ha
    rw [hw]
    exact ha

end AmplitudeNorm.ComplexPhysicalScalarCompiler
