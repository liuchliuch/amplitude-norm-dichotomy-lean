import AmplitudeNorm.ClosedGroupComplexAlternative
import AmplitudeNorm.FixedAlgebraicApproximation

namespace AmplitudeNorm.RealProjectiveSource
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real source matrices retain an actual complex source and a nonzero algebraic
normalizing scalar. No closure element is used as an actual source. -/
noncomputable def realSource (A : Submonoid (Matrix ι ι ℂ)) : Submonoid (Matrix ι ι ℝ) where
  carrier := {R | ∃ M ∈ A, ∃ c : ℂ, c ≠ 0 ∧ IsAlgebraic ℚ c ∧ c • M = R.map Complex.ofReal}
  one_mem' := by
    refine ⟨1,A.one_mem,1,one_ne_zero,isAlgebraic_one,?_⟩
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
  mul_mem' := by
    rintro R S ⟨M,hM,c,hc,hca,hR⟩ ⟨N,hN,d,hd,hda,hS⟩
    refine ⟨M*N,A.mul_mem hM hN,c*d,mul_ne_zero hc hd,hca.mul hda,?_⟩
    calc
      _ = (c • M)*(d • N) := by simp [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm c d]
      _ = R.map Complex.ofReal * S.map Complex.ofReal := by rw [hR,hS]
      _ = _ := by ext i j; simp [Matrix.mul_apply]

noncomputable def realUnits (A : Submonoid (Matrix ι ι ℂ)) : Submonoid (Matrix ι ι ℝ)ˣ :=
  (realSource A).comap (Units.coeHom _)

theorem realSource_algebraic (A : Submonoid (Matrix ι ι ℂ))
    (hA : ∀ M ∈ A, ∀ i j, IsAlgebraic ℚ (M i j))
    {R : Matrix ι ι ℝ} (hR : R ∈ realSource A) : ∀ i j, IsAlgebraic ℚ (R i j) := by
  obtain ⟨M,hM,c,hc,hca,he⟩ := hR
  intro i j
  have hh := congrArg (fun N : Matrix ι ι ℂ => N i j) he
  change c * M i j = (R i j : ℂ) at hh
  have ha : IsAlgebraic ℚ ((R i j : ℝ) : ℂ) := by
    rw [← hh]
    exact hca.mul (hA M hM i j)
  exact (FixedAlgebraicApproximation.algebraic_re_im _ ha).1

/-- Every nonzero pivot gives a real normalization, not just an existential phase. -/
theorem pivot_real {M : Matrix ι ι ℂ} {a b : ι} (hab : M a b ≠ 0)
    (hreal : ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, (c*M i j).im = 0) :
    ∀ i j, ((M a b)⁻¹*M i j).im = 0 := by
  obtain ⟨c,hc,hr⟩ := hreal
  intro i j
  have he : (M a b)⁻¹*M i j = (c*M i j)/(c*M a b) := by
    field_simp
  rw [he,Complex.div_im,hr i j,hr a b]
  simp

noncomputable def pivotMatrix (a b : ι) (M : Matrix ι ι ℂ) : Matrix ι ι ℝ :=
  ((M a b)⁻¹ • M).map Complex.re

theorem pivotMatrix_lift {M : Matrix ι ι ℂ} {a b : ι} (hab : M a b ≠ 0)
    (hreal : ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, (c*M i j).im = 0) :
    (pivotMatrix a b M).map Complex.ofReal = (M a b)⁻¹ • M := by
  ext i j
  apply Complex.ext
  · rfl
  · simpa [pivotMatrix,Matrix.map_apply,Matrix.smul_apply] using (pivot_real hab hreal i j).symm

theorem pivotMatrix_mem (A : Submonoid (Matrix ι ι ℂ))
    (hA : ∀ M ∈ A, ∀ i j, IsAlgebraic ℚ (M i j))
    {M : Matrix ι ι ℂ} (hM : M ∈ A) {a b : ι} (hab : M a b ≠ 0)
    (hreal : ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, (c*M i j).im = 0) :
    pivotMatrix a b M ∈ realSource A :=
  ⟨M,hM,_,inv_ne_zero hab,(hA M hM a b).inv,(pivotMatrix_lift hab hreal).symm⟩

theorem pivotMatrix_smul (a b : ι) (c : ℂ) (hc : c ≠ 0) (M : Matrix ι ι ℂ) :
    pivotMatrix a b (c • M) = pivotMatrix a b M := by
  ext i j
  simp only [pivotMatrix,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]
  congr 1
  by_cases hm : M a b = 0
  · simp [hm]
  · field_simp

theorem continuousAt_pivotMatrix {M : Matrix ι ι ℂ} {a b : ι} (hab : M a b ≠ 0) :
    ContinuousAt (pivotMatrix a b) M := by
  apply continuousAt_pi.2
  intro i
  apply continuousAt_pi.2
  intro j
  have hc : ContinuousAt (fun N : Matrix ι ι ℂ => N a b) M := ((continuous_apply b).comp (continuous_apply a)).continuousAt
  have he : ContinuousAt (fun N : Matrix ι ι ℂ => N i j) M := ((continuous_apply j).comp (continuous_apply i)).continuousAt
  exact Complex.continuous_re.continuousAt.comp ((hc.inv₀ hab).mul he)

end AmplitudeNorm.RealProjectiveSource
