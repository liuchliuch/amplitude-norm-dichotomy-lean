import AmplitudeNorm.CoherentControlRecoveryCommonEigenvectors

/-! The conditional family for every output cut is constructed from the
original physical unitary, using independently ordered legal boundary ports. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentControl
open scoped ComplexOrder

theorem computationalZ_splitAt {n : ℕ} (i : Fin (n+1)) :
    computationalZ (α := Bits n)=
      (1-(2 : ℂ) • bitProjector i).submatrix (splitAt i) (splitAt i) := by
  ext ⟨a,s⟩ ⟨b,t⟩
  cases a <;> cases b <;> by_cases h : s=t <;>
    simp [computationalZ_apply,Matrix.submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,bitProjector,Matrix.diagonal_apply,Matrix.one_apply,
      (splitAt i).injective.eq_iff,splitAt_bit,h] <;> norm_num

theorem forward_transported_splitAt {n : ℕ} (U : QMatrix (n+1)) (i j : Fin (n+1)) :
    (U.submatrix (splitAt j) (splitAt i))*computationalZ*
      (U.submatrix (splitAt j) (splitAt i)).conjTranspose =
      (U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose).submatrix (splitAt j) (splitAt j) := by
  rw [computationalZ_splitAt i]
  change U.submatrix (splitAt j) (splitAt i)*
    (1-(2 : ℂ) • bitProjector i).submatrix (splitAt i) (splitAt i)*
    U.conjTranspose.submatrix (splitAt i) (splitAt j)=_
  rw [Matrix.submatrix_mul_equiv U (1-(2 : ℂ) • bitProjector i) (splitAt j) (splitAt i) (splitAt i)]
  exact Matrix.submatrix_mul_equiv _ _ (splitAt j) (splitAt i) (splitAt j)

theorem bitInvolutions_commute {n : ℕ} (i j : Fin n) :
    (1-(2 : ℂ) • bitProjector i)*(1-(2 : ℂ) • bitProjector j)=
      (1-(2 : ℂ) • bitProjector j)*(1-(2 : ℂ) • bitProjector i) := by
  apply diagonal_matrices_commute
  all_goals intro x y hxy; simp [bitProjector,Matrix.one_apply,Matrix.diagonal_apply,hxy]

theorem forward_transported_bitInvolutions_commute {n : ℕ} (U : QMatrix n)
    (hU : U*U.conjTranspose=1) (i j : Fin n) :
    (U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose)*
        (U*(1-(2 : ℂ) • bitProjector j)*U.conjTranspose)=
      (U*(1-(2 : ℂ) • bitProjector j)*U.conjTranspose)*
        (U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose) := by
  have hV : U.conjTranspose*U=1 := mul_eq_one_comm.mp hU
  have hm (A B : QMatrix n) :
      (U*A*U.conjTranspose)*(U*B*U.conjTranspose)=U*(A*B)*U.conjTranspose := by
    calc
      _ = U*(A*(U.conjTranspose*U)*B)*U.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV,Matrix.mul_one]
  rw [hm,hm,bitInvolutions_commute]

/-- A conditional decomposition at any independent input/output wire pair,
with the original U retained as the only physical-unitary premise. -/
theorem coherent_finiteQ_positive_action_at {G : Library} {n : ℕ}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (hf : (orthogonalRaySet G).Finite)
    (U : QMatrix (n+1)) (hU : U*U.conjTranspose=1)
    (hu : U ∈ rectangularClosure G (n+1) (n+1)) (i j : Fin (n+1)) :
    ∃ V : Matrix Bool Bool ℂ, ∃ C P : Matrix (Bits n) (Bits n) ℂ,
      V*V.conjTranspose=1 ∧
      (U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose).submatrix (splitAt j) (splitAt j)=
        conditionalOperator (axisOfFrame V) C P ∧
      C.IsHermitian ∧ IsStarProjection P ∧ P.PosSemidef ∧
      C*P=0 ∧ P*C=0 ∧ C*C=1-P := by
  let e := Equiv.swap j (Fin.last n)
  let f := Equiv.swap i (Fin.last n)
  obtain ⟨V,C,P,hV,he,hh⟩ := coherent_finiteQ_positive_action hfilter hcoh hf
    (orderedReindex e f U) (orderedReindex_unitary e f U hU) (orderedReindex_available e f U hu)
  refine ⟨V,C,P,hV,?_,hh⟩
  change (U.submatrix (splitAt j) (splitAt i))*computationalZ*
      (U.submatrix (splitAt j) (splitAt i)).conjTranspose=
    conditionalOperator (axisOfFrame V) C P at he
  rwa [forward_transported_splitAt] at he

/-- All fields of the one-output conditional family, including commutation,
are derived from the finite-Q physical branch. -/
theorem coherent_finiteQ_conditionalFamily_at {G : Library} {n : ℕ}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (hf : (orthogonalRaySet G).Finite)
    (U : QMatrix (n+1)) (hU : U*U.conjTranspose=1)
    (hu : U ∈ rectangularClosure G (n+1) (n+1)) (j : Fin (n+1)) :
    ∃ F : ConditionalFamily (Fin (n+1)) (Bits n), ∀ i,
      F.operator i=(U*(1-(2 : ℂ) • bitProjector i)*U.conjTranspose).submatrix (splitAt j) (splitAt j) := by
  choose V C P hV he hc hP hp hcp hpc hcc using
    fun i => coherent_finiteQ_positive_action_at hfilter hcoh hf U hU hu i j
  let F : ConditionalFamily (Fin (n+1)) (Bits n) := {
    frame := V
    common := C
    projection := P
    unitary := hV
    common_hermitian := hc
    projection_hermitian := fun i => (hP i).2
    common_square := hcc
    projection_square := fun i => (hP i).1
    common_projection := hcp
    projection_common := hpc
    commute := by
      intro a b
      rw [← he a,← he b]
      rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
        forward_transported_bitInvolutions_commute U hU a b]
  }
  exact ⟨F,fun i => (he i).symm⟩

end AmplitudeNorm.CoherentControlRecovery
