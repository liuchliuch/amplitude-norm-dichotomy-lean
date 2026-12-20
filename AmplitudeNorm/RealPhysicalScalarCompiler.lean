import AmplitudeNorm.RealDensityCompiler
import AmplitudeNorm.RealProjectiveWords
import AmplitudeNorm.PhysicalAtlasRealization
import AmplitudeNorm.CompilerScalarBounds
import AmplitudeNorm.CompilerScalarField
import AmplitudeNorm.RealCompilerScalarBounds

/-! Actual physical realization of the real-density compiler. The invariant
chart set inside the complex ambient space consists only of embedded real vectors. -/
noncomputable section
namespace AmplitudeNorm.RealPhysicalScalarCompiler
open scoped MatrixGroups
open ProjectiveWords ContractingWords PhysicalCompilerWord RealProjectiveWords

 theorem physical_scalar_compiler {G : Library} {k n u : ℕ}
    (embed : Matrix (Bits k) (Option (Fin n)) ℂ)
    (S : Set (GL (Option (Fin n)) ℝ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin n)) ℝ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (hphysical : ∀ B ∈ S, ∃ T : Gadget G k k, ∃ ν : ℂ,
      ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧ T.matrix * embed =
        ν • (embed * B.val.map Complex.ofReal))
    (seed : Fin u → Fin n → ℝ) (hseed : ∀ r j, IsAlgebraic ℚ (seed r j))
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
      (∀ r d, ∃ w : List (Fin t), ∃ s : ℂ, ∃ z : Fin n → ℝ,
        f r d = w.map Fin.val ∧ w.length = d ∧ s ≠ 0 ∧ IsAlgebraic ℚ s ∧
        (compile letters w).matrix.mulVec (embed.mulVec (Pi.single none 1)) =
          s • embed.mulVec (liftVec (chart z)) ∧
        ‖(WithLp.toLp 2 (chart z) : EuclideanSpace ℝ (Option (Fin n))) -
          WithLp.toLp 2 (chart (seed r))‖ ≤ (R : ℝ) * (1 / 3 : ℝ)^d ∧
        |Real.log ‖scale r * s‖| ≤ logBound r * (d+1) ∧
        ((eval r (f r d) : F.fixedField) : ℂ) = scale r * s ∧
        ∀ p, |(approx r (f r d,p) : ℝ) - ‖scale r * s‖| ≤ ‖scale r * s‖ / (2 : ℝ)^p) := by
  obtain ⟨R, hR, t, A, f, hsource, hden, hinv, hfp, herr⟩ :=
    RealDensityCompiler.from_projective_SL_with_atlas S halg hdense seed hseed
  let AC : Fin t → GL (Option (Fin n)) ℂ := fun i => Matrix.GeneralLinearGroup.map Complex.ofRealHom (A i)
  let SC := Matrix.GeneralLinearGroup.map Complex.ofRealHom '' S
  have hpc : ∀ B ∈ SC, ∃ T : Gadget G k k, ∃ ν : ℂ,
      ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧ T.matrix * embed = ν • (embed * B.val) := by
    rintro _ ⟨B, hB, rfl⟩
    exact hphysical B hB
  have hsrc : ∀ i, ∃ B ∈ SC, ∃ c : ℂ,
      c ≠ 0 ∧ IsAlgebraic ℚ c ∧ c • B.val = (AC i).val := by
    intro i
    obtain ⟨B, hB, c, hc, hca, he⟩ := hsource i
    refine ⟨Matrix.GeneralLinearGroup.map Complex.ofRealHom B, ⟨B, hB, rfl⟩,
      (c : ℂ), by exact_mod_cast hc, hca.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ), ?_⟩
    ext j l
    change (c : ℂ) * (B.val j l : ℂ) = ((A i).val j l : ℂ)
    have hh := congrFun (congrFun he j) l
    exact_mod_cast hh
  obtain ⟨letters, μ, hμ, hμalg, hsector⟩ :=
    PhysicalAtlasRealization.finite_realization embed SC hpc AC hsrc
  have hA : ∀ i j l, IsAlgebraic ℚ ((AC i).val j l) := by
    intro i j l
    obtain ⟨B, hB, c, hc, hca, hh⟩ := hsource i
    have ha : IsAlgebraic ℚ ((A i).val j l) := by
      rw [← hh]
      exact hca.mul (halg B hB j l)
    exact ha.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  have hC : ∀ i j l, IsAlgebraic ℚ ((μ i • (AC i).val) j l) :=
    fun i j l => (hμalg i).mul (hA i j l)
  obtain ⟨approx, haFP, haerr⟩ := CompilerScalarField.exists_modulus_evaluator
    (fun i => μ i • (AC i).val) hC scale hscale
  obtain ⟨F, eval, heFP, heval⟩ := CompilerScalarField.exists_evaluator
    (fun i => μ i • (AC i).val) hC scale hscale
  let B : Set (Fin n → ℝ) := {x | ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ≤ 3 * (R : ℝ)}
  have hz : (0 : Fin n → ℂ) ∈ liftVec '' B := by
    refine ⟨0, ?_, rfl⟩
    have hRr : (0 : ℝ) < R := by exact_mod_cast hR
    change ‖(WithLp.toLp 2 (0 : Fin n → ℝ) : EuclideanSpace ℝ (Fin n))‖ ≤ _
    simp only [WithLp.toLp_zero, norm_zero]
    positivity
  have hi : ∀ i x, x ∈ B → action (A i).val x ∈ B := by
    intro i x hx
    exact hinv i (WithLp.toLp 2 x) hx
  have hiC := lifted_invariance (fun i => (A i).val) hi
  have hdC := lifted_safety (fun i => (A i).val) hden
  have hlog : ∀ r, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List (Fin t),
      |Real.log ‖scale r * ((w.map μ).prod * scalarProduct
        (fun i => action (AC i).val) (fun i => denominator (AC i).val) w 0)‖| ≤ C * (w.length+1) := by
    intro r
    have hRr : (0 : ℝ) < R := by exact_mod_cast hR
    exact RealCompilerScalarBounds.physical_scaled_log_bound (fun i => (A i).val) μ hμ
      (show 0 ≤ 3 * (R : ℝ) by positivity) hden hi (scale r) (hscale_ne r)
  choose logBound hlog0 hlog using hlog
  refine ⟨R, hR, t, letters, f, approx, F, eval, logBound, hlog0, hfp, haFP, heFP, ?_⟩
  intro r d
  obtain ⟨w, hw, hlen, he⟩ := herr r d
  let s := (w.map μ).prod * scalarProduct
    (fun i => action (AC i).val) (fun i => denominator (AC i).val) w 0
  let z := word (fun i => action (A i).val) w 0
  refine ⟨w, s, z, hw, hlen, physical_scalar_ne_zero _ μ hμ hz hiC hdC w,
    (normalization_product_algebraic μ hμalg w).mul (variable_scalar_algebraic _ hA hz hiC hdC w), ?_, ?_, ?_, ?_, ?_⟩
  · have ho := physical_output letters embed _ μ hsector hz hiC hdC w
    have hwc := word_lift (fun i => (A i).val) w (0 : Fin n → ℝ)
    change word (fun i => action (AC i).val) w 0 = liftVec z at hwc
    rw [hwc] at ho
    have hchart : chart (liftVec z) = liftVec (chart z) := by
      funext j
      cases j <;> rfl
    rw [hchart] at ho
    exact ho
  · rw [chart_euclidean_distance]
    have ht := word_euclidean (fun i => (A i).val) w (0 : Fin n → ℝ)
    simp only [WithLp.toLp_zero] at ht
    rw [ht] at he
    exact he
  · simpa only [hlen] using hlog r w
  · rw [hw, heval]
    have hev := CompilerScalarBounds.physical_scalar_entry (fun i => (AC i).val) μ hz hiC hdC w
    change matrixWord (fun i => μ i • (AC i).val) w none none = s at hev
    rw [hev]
  · intro p
    have ha := haerr r w p
    have hev := CompilerScalarBounds.physical_scalar_entry (fun i => (AC i).val) μ hz hiC hdC w
    change matrixWord (fun i => μ i • (AC i).val) w none none = s at hev
    rw [hev] at ha
    rw [hw]
    exact ha

end AmplitudeNorm.RealPhysicalScalarCompiler
