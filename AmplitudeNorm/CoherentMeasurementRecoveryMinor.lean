import AmplitudeNorm.CoherentMeasurementRecoveryBranch
import AmplitudeNorm.CompactUnaryTwoByTwo

/-! A downstream nonsingular two-column contraction forces a nonzero row
minor BEFORE any parameter specialization. All statements hold over an
arbitrary commutative ring, hence also over the full multivariate polynomial
ring containing the free input and every still-unfixed boundary coordinate. -/
namespace AmplitudeNorm.CoherentMeasurementRecovery

variable {R m : Type*} [CommRing R] [Fintype m]

/-- Two-column determinant expansion, with no field or rank assumptions. -/
theorem det_contraction_expansion (A : Matrix m (Fin 2) R)
    (B : Matrix (Fin 2) m R) :
    (B * A).det = ∑ i, ∑ j,
      B 0 i * B 1 j * (A i 0 * A j 1 - A i 1 * A j 0) := by
  classical
  simp only [Matrix.det_fin_two, Matrix.mul_apply]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1 <;> rw [Finset.sum_comm] <;>
    apply Finset.sum_congr rfl <;> intro i hi <;>
    apply Finset.sum_congr rfl <;> intro j hj <;> ring

/-- Nonzero downstream determinant forces an actual nonzero two-row minor.
In particular, take R to be a multivariate polynomial ring: no variable,
including the optional free input, is specialized by this argument. -/
theorem exists_nonzero_minor_of_det_contraction (A : Matrix m (Fin 2) R)
    (B : Matrix (Fin 2) m R) (h : (B * A).det ≠ 0) :
    ∃ rows : Fin 2 → m, (A.submatrix rows id).det ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  apply h
  rw [det_contraction_expansion]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  have hz := hn (![i, j])
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, id_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hz
  rw [hz, mul_zero]

/-- The same nonsingularity-to-minor bridge in the physical unary index type. -/
theorem exists_nonzero_unary_minor_of_det_contraction
    (A : Matrix m (Bits 1) R) (B : Matrix (Bits 1) m R)
    (h : (B * A).det ≠ 0) :
    ∃ rows : Bits 1 → m, (A.submatrix rows id).det ≠ 0 := by
  classical
  let e := CompactUnary.unaryFin
  have he : ((B.submatrix e id) * (A.submatrix id e)).det ≠ 0 := by
    have heq : (B.submatrix e id) * (A.submatrix id e) = (B * A).submatrix e e := by
      ext i j
      rfl
    rw [heq, Matrix.det_submatrix_equiv_self]
    exact h
  obtain ⟨rows, hr⟩ := exists_nonzero_minor_of_det_contraction
    (A.submatrix id e) (B.submatrix e id) he
  refine ⟨rows ∘ e.symm, ?_⟩
  intro hz
  apply hr
  have heq : (A.submatrix (rows ∘ e.symm) id).submatrix e e =
      (A.submatrix id e).submatrix rows id := by
    ext i j
    simp [Matrix.submatrix_apply, e]
  rw [← heq, Matrix.det_submatrix_equiv_self, hz]

end AmplitudeNorm.CoherentMeasurementRecovery
