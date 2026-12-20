import AmplitudeNorm.CoherentControlRecoverySimpleSpectrum

/-! The full commutant and real column eigenvalues of transported literal
computational involutions, in arbitrary output coordinates. -/
noncomputable section
namespace AmplitudeNorm.CoherentSpectrumRecovery
open CoherentControlRecovery

theorem transported_bitInvolution {n : ℕ} (U : QMatrix n)
    (hU : U*U.conjTranspose=1) (i : Fin n) :
    U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose=
      1-(2 : ℂ) • (U*bitProjector i*U.conjTranspose) := by
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,hU]

theorem commute_of_shifted_double {α : Type*} [Fintype α] [DecidableEq α]
    (T P : Matrix α α ℂ) (h : T*(1-(2 : ℂ) • P)=(1-(2 : ℂ) • P)*T) :
    T*P=P*T := by
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul] at h
  ext x y
  have he := congrArg (fun M : Matrix α α ℂ => M x y) h
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at he
  linear_combination -(1/2 : ℂ) * he

theorem bitInvolution_commutant_commutative {n : ℕ} (U T S : QMatrix n)
    (hU : U*U.conjTranspose=1)
    (ht : ∀ i : Fin n, T*(U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose)=
      (U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose)*T)
    (hs : ∀ i : Fin n, S*(U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose)=
      (U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose)*S) : T*S=S*T := by
  apply computational_commutant_commutative U T S hU
  · intro i
    apply commute_of_shifted_double
    simpa only [transported_bitInvolution U hU] using ht i
  · intro i
    apply commute_of_shifted_double
    simpa only [transported_bitInvolution U hU] using hs i

theorem reindexed_bitInvolution_commutant_commutative {n : ℕ}
    {α : Type*} [Fintype α] [DecidableEq α] (E : α ≃ Bits n)
    (U : QMatrix n) (hU : U*U.conjTranspose=1) (T S : Matrix α α ℂ)
    (ht : ∀ i : Fin n,
      T*(U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose).submatrix E E=
      (U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose).submatrix E E*T)
    (hs : ∀ i : Fin n,
      S*(U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose).submatrix E E=
      (U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose).submatrix E E*S) :
    T*S=S*T := by
  let R := Matrix.reindexAlgEquiv ℂ ℂ E
  apply R.injective
  simp only [map_mul]
  apply bitInvolution_commutant_commutative U (R T) (R S) hU
  · intro i
    have h := congrArg R (ht i)
    simp only [map_mul] at h
    simpa [R,Matrix.reindex_apply] using h
  · intro i
    have h := congrArg R (hs i)
    simp only [map_mul] at h
    simpa [R,Matrix.reindex_apply] using h

theorem unitary_column_ne_zero {n : ℕ} (U : QMatrix n)
    (hU : U*U.conjTranspose=1) (x : Bits n) : (fun y => U y x) ≠ 0 := by
  intro hz
  have hV : U.conjTranspose*U=1 := mul_eq_one_comm.mp hU
  have he := congrArg (fun M : QMatrix n => M x x) hV
  have hc (y : Bits n) : U y x=0 := congrFun hz y
  simp only [Matrix.mul_apply,hc,mul_zero,Finset.sum_const_zero,Matrix.one_apply_eq] at he
  exact zero_ne_one he

theorem unitary_column_real_eigen {n : ℕ} (U : QMatrix n)
    (hU : U*U.conjTranspose=1) (x : Bits n) (i : Fin n) :
    (U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose).mulVec (fun y => U y x)=
      ((if x i then -1 else 1 : ℝ) : ℂ) • (fun y => U y x) := by
  have hV : U.conjTranspose*U=1 := mul_eq_one_comm.mp hU
  have he : (U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose)*U=
      U*(1-(2 : ℂ) • bitProjector i) := by
    simp only [Matrix.mul_assoc,hV,Matrix.mul_one]
  ext y
  change ((U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose)*U) y x=_
  rw [he]
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,bitProjector,
    Matrix.mul_diagonal,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Pi.smul_apply]
  cases hx : x i <;> simp [hx] <;> ring

theorem reindexed_unitary_column_ne_zero {n : ℕ}
    {α : Type*} (E : α ≃ Bits n) (U : QMatrix n)
    (hU : U*U.conjTranspose=1) (x : Bits n) : (fun y => U (E y) x) ≠ 0 := by
  intro hz
  apply unitary_column_ne_zero U hU x
  funext y
  have he := congrFun hz (E.symm y)
  simpa using he

theorem reindexed_unitary_column_real_eigen {n : ℕ}
    {α : Type*} [Fintype α] (E : α ≃ Bits n) (U : QMatrix n)
    (hU : U*U.conjTranspose=1) (x : Bits n) (i : Fin n) :
    ((U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose).submatrix E E).mulVec
      (fun y => U (E y) x)=
      ((if x i then -1 else 1 : ℝ) : ℂ) • (fun y => U (E y) x) := by
  rw [Matrix.submatrix_mulVec_equiv]
  have he := unitary_column_real_eigen U hU x i
  have hf : (fun y => U (E y) x) ∘ E.symm=(fun y => U y x) := by funext y; simp
  rw [hf,he]
  rfl

end AmplitudeNorm.CoherentSpectrumRecovery
