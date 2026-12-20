import AmplitudeNorm.DeterminantOnePermutations

namespace AmplitudeNorm.FiniteSpecialLinearTwirl
open Matrix
open DeterminantOneSigns DeterminantOnePermutations
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [AddGroup ι]

noncomputable def conjugator (a : ι) (b : ι × signs (ι := ι)) : SpecialLinearGroup ι ℝ :=
  adjusted a (Equiv.addRight b.1) * matrix b.2

@[simp] theorem conjugator_identity (a : ι) :
    conjugator a (0, (1 : signs (ι := ι))) = 1 := by
  have hperm : Equiv.addRight (0 : ι) = (1 : Equiv.Perm ι) := by ext i; simp
  apply Subtype.ext
  change (correction a (Equiv.addRight 0) * (Equiv.addRight (0 : ι)).permMatrix ℝ) *
    Matrix.diagonal (value (1 : signs (ι := ι))) = 1
  have hv : value (1 : signs (ι := ι)) = fun _ => (1 : ℝ) := by
    funext i
    simp [DeterminantOneSigns.value]
  simp [correction,hperm,hv]

/-- A concrete finite family of real special-linear conjugations annihilates
all trace-zero matrices. No averaging operation is claimed to be a physical gate. -/
theorem sum_conjugate (a : ι) (M : Matrix ι ι ℝ)
    (hthird : ∀ i j : ι, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k) :
    (∑ b : ι × signs (ι := ι), (conjugator a b : Matrix ι ι ℝ) * M *
      (↑((conjugator a b)⁻¹) : Matrix ι ι ℝ)) =
    (Fintype.card (signs (ι := ι)) : ℝ) • (Matrix.trace M • (1 : Matrix ι ι ℝ)) := by
  rw [Fintype.sum_prod_type]
  have he (b : ι) (d : signs (ι := ι)) :
      (conjugator a (b,d) : Matrix ι ι ℝ) * M *
        (↑((conjugator a (b,d))⁻¹) : Matrix ι ι ℝ) =
      (adjusted a (Equiv.addRight b) : Matrix ι ι ℝ) *
        ((matrix d : Matrix ι ι ℝ) * M * (↑((matrix d)⁻¹) : Matrix ι ι ℝ)) *
        (↑((adjusted a (Equiv.addRight b))⁻¹) : Matrix ι ι ℝ) := by
    simp only [conjugator,_root_.mul_inv_rev,SpecialLinearGroup.coe_mul]
    noncomm_ring
  simp_rw [he]
  change (∑ b : ι, ∑ d : signs (ι := ι),
    (adjusted a (Equiv.addRight b) : Matrix ι ι ℝ) *
      ((matrix d : Matrix ι ι ℝ) * M * (↑((matrix d)⁻¹) : Matrix ι ι ℝ)) *
      (↑((adjusted a (Equiv.addRight b))⁻¹) : Matrix ι ι ℝ)) = _
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, diagonal_twirl M hthird]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [← Finset.smul_sum, diagonal_translation_twirl]
  rfl

/-- The same available real conjugators twirl complex matrices, including their
imaginary parts. -/
theorem sum_conjugate_complex (a : ι) (M : Matrix ι ι ℂ)
    (hthird : ∀ i j : ι, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k) :
    (∑ b : ι × signs (ι := ι),
      (conjugator a b : Matrix ι ι ℝ).map Complex.ofReal * M *
      (↑((conjugator a b)⁻¹) : Matrix ι ι ℝ).map Complex.ofReal) =
    (Fintype.card (signs (ι := ι)) : ℂ) • (Matrix.trace M • (1 : Matrix ι ι ℂ)) := by
  have hr := sum_conjugate a (M.map Complex.re) hthird
  have hi := sum_conjugate a (M.map Complex.im) hthird
  ext i j
  apply Complex.ext
  · have h := congrArg (fun N : Matrix ι ι ℝ => N i j) hr
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply,
      Complex.mul_re, Matrix.trace, Matrix.diag, Matrix.one_apply, apply_ite,
      Finset.mul_sum, Finset.sum_mul] using h
  · have h := congrArg (fun N : Matrix ι ι ℝ => N i j) hi
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply,
      Complex.mul_im, Matrix.trace, Matrix.diag, Matrix.one_apply, apply_ite,
      Finset.mul_sum, Finset.sum_mul] using h

end AmplitudeNorm.FiniteSpecialLinearTwirl
