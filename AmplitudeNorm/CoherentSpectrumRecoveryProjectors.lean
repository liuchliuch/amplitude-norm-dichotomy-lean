import AmplitudeNorm.CoherentSpectrumRecoveryColumns

/-! Nonzero projections in the computational full commutant fix an actual
column. This is a finite-dimensional spectral argument, with no chosen
eigenbasis or nonzero eigenspace supplied as an assumption. -/
noncomputable section
namespace AmplitudeNorm.CoherentSpectrumRecovery
open CoherentControlRecovery

theorem bitInvolution_commutant_diagonal {n : ℕ} (U P : QMatrix n)
    (hU : U*U.conjTranspose=1)
    (hp : ∀ i : Fin n, P*(U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose)=
      (U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose)*P) :
    (U.conjTranspose*P*U).IsDiag := by
  apply conjugate_commutant_diagonal U P hU
  intro i
  apply commute_of_shifted_double
  simpa only [transported_bitInvolution U hU] using hp i

theorem nonzero_commutant_projection_fixes_column {n : ℕ} (U P : QMatrix n)
    (hU : U*U.conjTranspose=1) (hp0 : P ≠ 0) (hpp : P*P=P)
    (hp : ∀ i : Fin n, P*(U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose)=
      (U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose)*P) :
    ∃ x : Bits n, P.mulVec (fun y => U y x)=(fun y => U y x) := by
  let D := U.conjTranspose*P*U
  have hd : D.IsDiag := bitInvolution_commutant_diagonal U P hU hp
  have hUD : U*D=P*U := by
    simp only [D,← Matrix.mul_assoc,hU,Matrix.one_mul]
  have hD0 : D ≠ 0 := by
    intro hz
    have he := congrArg (fun M : QMatrix n => M*U.conjTranspose) hUD
    rw [hz,Matrix.mul_zero,Matrix.zero_mul] at he
    simp only [Matrix.mul_assoc,hU,Matrix.mul_one] at he
    exact hp0 he.symm
  have hDD : D*D=D := by
    calc
      _ = U.conjTranspose*(P*(U*U.conjTranspose)*P)*U := by simp only [D,Matrix.mul_assoc]
      _ = D := by rw [hU,Matrix.mul_one,hpp]
  obtain ⟨x,hx⟩ : ∃ x : Bits n, D x x ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hD0
    rw [← hd.diagonal_diag]
    ext x y
    simp [Matrix.diagonal_apply,Matrix.diag_apply,hn]
  have hdx : D x x=1 := by
    have he := congrArg (fun M : QMatrix n => M x x) hDD
    rw [← hd.diagonal_diag,Matrix.diagonal_mul_diagonal] at he
    simp only [Matrix.diagonal_apply_eq,Matrix.diag_apply] at he
    exact (mul_eq_left₀ hx).mp he
  refine ⟨x,?_⟩
  ext y
  change (P*U) y x=U y x
  rw [← hUD,← hd.diagonal_diag,Matrix.mul_diagonal,Matrix.diag_apply,hdx,mul_one]

theorem reindexed_nonzero_commutant_projection_fixes_column {n : ℕ}
    {α : Type*} [Fintype α] [DecidableEq α] (E : α ≃ Bits n)
    (U : QMatrix n) (hU : U*U.conjTranspose=1) (P : Matrix α α ℂ)
    (hp0 : P ≠ 0) (hpp : P*P=P)
    (hp : ∀ i : Fin n,
      P*(U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose).submatrix E E=
      (U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose).submatrix E E*P) :
    ∃ x : Bits n, P.mulVec (fun y => U (E y) x)=(fun y => U (E y) x) := by
  let R := Matrix.reindexAlgEquiv ℂ ℂ E
  have hn : R P ≠ 0 := by
    intro hz
    apply hp0
    apply R.injective
    simpa using hz
  have hsq : R P*R P=R P := by rw [← map_mul,hpp]
  have hc (i : Fin n) : R P*(U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose)=
      (U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose)*R P := by
    have he := congrArg R (hp i)
    simp only [map_mul] at he
    simpa [R,Matrix.reindex_apply] using he
  obtain ⟨x,hx⟩ := nonzero_commutant_projection_fixes_column U (R P) hU hn hsq hc
  refine ⟨x,?_⟩
  have he := congrArg (fun v : Bits n → ℂ => v ∘ E) hx
  change ((P.submatrix E.symm E.symm).mulVec (fun y => U y x)) ∘ E=_ at he
  rw [Matrix.submatrix_mulVec_equiv] at he
  simpa [Function.comp_def] using he


end AmplitudeNorm.CoherentSpectrumRecovery
