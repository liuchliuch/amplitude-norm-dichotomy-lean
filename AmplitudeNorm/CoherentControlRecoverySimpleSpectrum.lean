import AmplitudeNorm.CoherentControlRecoveryAxisSupport

/-! The transported computational observables have a commutative full
commutant. This proves simple-spectrum consequences directly from entries,
without assuming a simultaneous eigenbasis theorem or a sector decomposition. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentControl

theorem commute_bitProjectors_diagonal {n : ℕ} (T : QMatrix n)
    (ht : ∀ i : Fin n, T*bitProjector i=bitProjector i*T) : T.IsDiag := by
  intro x y hxy
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra hn
    push Not at hn
    exact hxy (funext hn)
  have he := congrArg (fun M : QMatrix n => M x y) (ht i)
  simp only [bitProjector,Matrix.mul_diagonal,Matrix.diagonal_mul] at he
  cases hx : x i <;> cases hy : y i <;> simp_all

theorem conjugate_commutant_diagonal {n : ℕ} (U T : QMatrix n)
    (hU : U*U.conjTranspose=1)
    (ht : ∀ i : Fin n, T*(U*bitProjector i*U.conjTranspose)=
      (U*bitProjector i*U.conjTranspose)*T) :
    (U.conjTranspose*T*U).IsDiag := by
  have hV : U.conjTranspose*U=1 := mul_eq_one_comm.mp hU
  apply commute_bitProjectors_diagonal
  intro i
  calc
    _ = U.conjTranspose*(T*(U*bitProjector i*U.conjTranspose))*U := by
      simp only [Matrix.mul_assoc,hV,Matrix.mul_one]
    _ = U.conjTranspose*((U*bitProjector i*U.conjTranspose)*T)*U := by rw [ht i]
    _ = _ := by simp only [← Matrix.mul_assoc,hV,Matrix.one_mul]

theorem diagonal_matrices_commute {n : ℕ} (A B : QMatrix n) (ha : A.IsDiag) (hb : B.IsDiag) :
    A*B=B*A := by
  rw [← ha.diagonal_diag,← hb.diagonal_diag,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  exact mul_comm _ _

/-- Any two operators commuting with every transported computational
projector commute with one another. This is the exact simple-spectrum fact. -/
theorem computational_commutant_commutative {n : ℕ} (U T S : QMatrix n)
    (hU : U*U.conjTranspose=1)
    (ht : ∀ i : Fin n, T*(U*bitProjector i*U.conjTranspose)=
      (U*bitProjector i*U.conjTranspose)*T)
    (hs : ∀ i : Fin n, S*(U*bitProjector i*U.conjTranspose)=
      (U*bitProjector i*U.conjTranspose)*S) : T*S=S*T := by
  have he := diagonal_matrices_commute _ _ (conjugate_commutant_diagonal U T hU ht)
    (conjugate_commutant_diagonal U S hU hs)
  have hmul (A B : QMatrix n) :
      (U.conjTranspose*A*U)*(U.conjTranspose*B*U) = U.conjTranspose*(A*B)*U := by
    calc
      _ = U.conjTranspose*(A*(U*U.conjTranspose)*B)*U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.mul_one]
  rw [hmul,hmul] at he
  have h := congrArg (fun M : QMatrix n => U*M*U.conjTranspose) he
  simp only [← Matrix.mul_assoc,hU,Matrix.one_mul] at h
  simpa only [Matrix.mul_assoc,hU,Matrix.mul_one] using h

end AmplitudeNorm.CoherentControlRecovery
