import AmplitudeNorm.DeterminantOneSigns
import Mathlib.LinearAlgebra.Matrix.Permutation

namespace AmplitudeNorm.DeterminantOnePermutations
open Matrix Equiv
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def correction (a : ι) (σ : Perm ι) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun j => if j = a then (Perm.sign σ : ℝ) else 1)

theorem correction_square (a : ι) (σ : Perm ι) : correction a σ * correction a σ = 1 := by
  rw [correction, Matrix.diagonal_mul_diagonal]
  have hs : (Perm.sign σ : ℝ) * (Perm.sign σ : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  ext i j
  by_cases hij : i = j
  · subst j; by_cases hi : i = a <;> simp [hi,hs]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

noncomputable def adjusted (a : ι) (σ : Perm ι) : SpecialLinearGroup ι ℝ :=
  ⟨correction a σ * σ.permMatrix ℝ, by
    rw [Matrix.det_mul, correction, Matrix.det_diagonal, Matrix.det_permutation]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true]
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]⟩

theorem adjusted_inverse (a : ι) (σ : Perm ι) :
    (↑((adjusted a σ)⁻¹) : Matrix ι ι ℝ) = σ⁻¹.permMatrix ℝ * correction a σ := by
  have he : (adjusted a σ : Matrix ι ι ℝ) *
      (σ⁻¹.permMatrix ℝ * correction a σ) = 1 := by
    change (correction a σ * σ.permMatrix ℝ) * (σ⁻¹.permMatrix ℝ * correction a σ) = 1
    rw [mul_assoc, ← mul_assoc (σ.permMatrix ℝ), ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one, one_mul, correction_square]
  have hunit := congrArg (fun M : Matrix ι ι ℝ => (↑((adjusted a σ)⁻¹) : Matrix ι ι ℝ) * M) he
  simpa only [← mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, one_mul, mul_one] using hunit.symm

theorem adjusted_conjugate_diagonal (a : ι) (σ : Perm ι) (v : ι → ℝ) :
    (adjusted a σ : Matrix ι ι ℝ) * Matrix.diagonal v *
      (↑((adjusted a σ)⁻¹) : Matrix ι ι ℝ) = Matrix.diagonal (fun i => v (σ i)) := by
  rw [adjusted_inverse]
  change (correction a σ * σ.permMatrix ℝ) * Matrix.diagonal v *
    (σ⁻¹.permMatrix ℝ * correction a σ) = _
  have hp : σ.permMatrix ℝ * Matrix.diagonal v * σ⁻¹.permMatrix ℝ =
      Matrix.diagonal (fun i => v (σ i)) := by
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp [Matrix.submatrix_apply, Matrix.diagonal_apply, Equiv.Perm.inv_def, σ.injective.eq_iff]
  calc
    _ = correction a σ * (σ.permMatrix ℝ * Matrix.diagonal v * σ⁻¹.permMatrix ℝ) *
        correction a σ := by noncomm_ring
    _ = correction a σ * Matrix.diagonal (fun i => v (σ i)) * correction a σ := by rw [hp]
    _ = Matrix.diagonal (fun i => v (σ i)) := by
      rw [correction, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst j
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;>
          by_cases hi : i = a <;> simp [h,hi]
      · simp [Matrix.diagonal_apply_ne _ hij]

/-- Cyclic translations, corrected to determinant one, average a diagonal
matrix to its trace times I. The index type may be Fin 20 or Fin 32. -/
theorem diagonal_translation_twirl [AddGroup ι] (a : ι) (v : ι → ℝ) :
    (∑ b : ι, (adjusted a (Equiv.addRight b) : Matrix ι ι ℝ) * Matrix.diagonal v *
      (↑((adjusted a (Equiv.addRight b))⁻¹) : Matrix ι ι ℝ)) =
      (∑ i, v i) • (1 : Matrix ι ι ℝ) := by
  simp only [adjusted_conjugate_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simpa [Matrix.sum_apply] using (Fintype.sum_equiv (Equiv.addLeft i) (fun b => v (i+b)) v (fun b => rfl))
  · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply,
      Matrix.one_apply_ne hij]

end AmplitudeNorm.DeterminantOnePermutations
