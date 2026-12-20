import AmplitudeNorm.PositiveConjugationWords
import AmplitudeNorm.FiniteSpecialLinearTwirl
import AmplitudeNorm.DeterminantDerivative
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

namespace AmplitudeNorm.SpecialLinearResidual
open Matrix PositiveConjugationWords DeterminantDerivative
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

noncomputable local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) where
  norm_smul_le := by
    intro r M
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simpa using norm_smul_le (r : ℂ) M

noncomputable def constraintMap (c : ℂ) (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  1 + c • ((M.det-1) • (1 : Matrix ι ι ℂ))

noncomputable def constraintDerivative (c : ℂ) : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  (c • (traceDerivative (ι := ι)).smulRight (1 : Matrix ι ι ℂ)).restrictScalars ℝ

@[simp] theorem constraintDerivative_apply (c : ℂ) (M : Matrix ι ι ℂ) :
    constraintDerivative c M = c • (Matrix.trace M • (1 : Matrix ι ι ℂ)) := by
  simp [constraintDerivative]

theorem constraint_hasFDerivAt (c : ℂ) :
    HasFDerivAt (constraintMap (ι := ι) c) (constraintDerivative c) 1 := by
  have h := (((hasFDerivAt_det_one_operator (ι := ι)).sub_const 1).smul_const
    (1 : Matrix ι ι ℂ)).const_smul c
  have h' := h.const_add (1 : Matrix ι ι ℂ)
  exact h'.restrictScalars ℝ

@[simp] theorem constraint_one (c : ℂ) : constraintMap (ι := ι) c 1 = 1 := by
  simp [constraintMap]

theorem constraint_of_det_one (c : ℂ) {M : Matrix ι ι ℂ} (hM : M.det = 1) :
    constraintMap c M = 1 := by simp [constraintMap,hM]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem conjugate_det_one (u : (Matrix ι ι ℂ)ˣ) {M : Matrix ι ι ℂ}
    (hM : M.det = 1) : (conjugateLinear u M).det = 1 := by
  have hi : (u : Matrix ι ι ℂ) * (↑u⁻¹ : Matrix ι ι ℂ) = 1 := by simp
  have hd := congrArg Matrix.det hi
  simpa only [conjugateLinear_apply,Matrix.det_mul,hM,mul_one,Matrix.det_one] using hd

theorem correction_det_one (u : κ → (Matrix ι ι ℂ)ˣ) (e : κ)
    {M : Matrix ι ι ℂ} (hM : M.det = 1) : (correctionWord u e M).det = 1 := by
  have hall (l : List κ) : ((l.map (fun i => conjugateLinear (u i) M)).prod).det = 1 := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.prod_cons,Matrix.det_mul,
        conjugate_det_one (u i) hM,ih,one_mul]
  exact hall _

/-- A verified trace twirl yields actual local inverse closure in any closed
matrix semigroup containing those available conjugators and their inverses. -/
theorem local_inverse (S : Submonoid (Matrix ι ι ℂ)) (hS : IsClosed (S : Set (Matrix ι ι ℂ)))
    (u : κ → (Matrix ι ι ℂ)ˣ) (e : κ) (he : u e = 1) (c : ℂ)
    (hu : ∀ i, (u i : Matrix ι ι ℂ) ∈ S)
    (hinv : ∀ i, (↑((u i)⁻¹) : Matrix ι ι ℂ) ∈ S)
    (htwirl : ∀ M : Matrix ι ι ℂ, (∑ i, conjugateLinear (u i) M) =
      c • (Matrix.trace M • (1 : Matrix ι ι ℂ))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : (Matrix ι ι ℂ)ˣ, (w : Matrix ι ι ℂ) ∈ S →
      (w : Matrix ι ι ℂ).det = 1 → ‖(w : Matrix ι ι ℂ)-1‖ < δ →
      (↑w⁻¹ : Matrix ι ι ℂ) ∈ S := by
  have hlinear : (∑ i, conjugateLinear (u i)) = constraintDerivative c := by
    apply ContinuousLinearMap.ext
    intro M
    simpa only [ContinuousLinearMap.sum_apply,constraintDerivative_apply] using htwirl M
  have hR := residual_derivative u e he
  rw [hlinear] at hR
  exact PositiveWordInversion.local_inverse_of_matching_derivatives S hS
    (fun M => M.det = 1) (correctionWord u e) (constraintMap c) (constraintDerivative c)
    (fun x hx => correctionWord_mem S u e hu hinv hx)
    (fun x hx => by rw [Matrix.det_mul,correction_det_one u e hx,hx,one_mul])
    hR (constraint_hasFDerivAt c) (correctionWord_one u e) (constraint_one c)
    (fun x hx => constraint_of_det_one c hx)

/-- Concrete consequence of real SL containment: every sufficiently small
complex determinant-one element of the closed forward semigroup is reversible. -/
theorem inverse_near_one_of_realSL [AddGroup ι] (a : ι)
    (hthird : ∀ i j : ι, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k)
    (S : Submonoid (Matrix ι ι ℂ)) (hS : IsClosed (S : Set (Matrix ι ι ℂ)))
    (hSL : ∀ g : SpecialLinearGroup ι ℝ,
      (RealComplexControlIntegration.realSLtoComplexGL g : Matrix ι ι ℂ) ∈ S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : (Matrix ι ι ℂ)ˣ, (w : Matrix ι ι ℂ) ∈ S →
      (w : Matrix ι ι ℂ).det = 1 → ‖(w : Matrix ι ι ℂ)-1‖ < δ →
      (↑w⁻¹ : Matrix ι ι ℂ) ∈ S := by
  let u := fun b : ι × DeterminantOneSigns.signs (ι := ι) =>
    RealComplexControlIntegration.realSLtoComplexGL (FiniteSpecialLinearTwirl.conjugator a b)
  have he : u (0,1) = 1 := by simp [u]
  have hinv (b) : (↑((u b)⁻¹) : Matrix ι ι ℂ) =
      (↑((FiniteSpecialLinearTwirl.conjugator a b)⁻¹) : Matrix ι ι ℝ).map Complex.ofReal := by
    dsimp [u]
    rw [← map_inv]
    rfl
  apply local_inverse S hS u (0,1) he
    (Fintype.card (DeterminantOneSigns.signs (ι := ι)) : ℂ)
  · intro b
    exact hSL _
  · intro b
    dsimp [u]
    rw [← map_inv]
    exact hSL _
  · intro M
    simp only [conjugateLinear_apply,hinv]
    exact FiniteSpecialLinearTwirl.sum_conjugate_complex a M hthird

end AmplitudeNorm.SpecialLinearResidual
