import AmplitudeNorm.CoherentControlRecoveryNilpotentFrame
import AmplitudeNorm.OrderedProjectionRecoverySupport
import AmplitudeNorm.OrderedProjectionRecoverySum

/-! Cross-axis support orthogonality is derived from commutation and positivity,
not assumed as a new sector decomposition. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentControl
open scoped ComplexOrder
variable {α : Type*} [Fintype α] [DecidableEq α]

def unaryPartialTrace (Q : BipartiteMatrix α) : Matrix Bool Bool ℂ :=
  fun a b => ∑ s, Q (a,s) (b,s)

@[simp] theorem unaryPartialTrace_add (Q R : BipartiteMatrix α) :
    unaryPartialTrace (Q+R) = unaryPartialTrace Q + unaryPartialTrace R := by
  ext a b
  simp [unaryPartialTrace,Finset.sum_add_distrib]

@[simp] theorem unaryPartialTrace_sub (Q R : BipartiteMatrix α) :
    unaryPartialTrace (Q-R) = unaryPartialTrace Q - unaryPartialTrace R := by
  ext a b
  simp [unaryPartialTrace,Finset.sum_sub_distrib]

@[simp] theorem unaryPartialTrace_zero : unaryPartialTrace (0 : BipartiteMatrix α) = 0 := by
  ext a b
  simp [unaryPartialTrace]

theorem unaryPartialTrace_kronecker (M : Matrix Bool Bool ℂ) (C : Matrix α α ℂ) :
    unaryPartialTrace (Matrix.kronecker M C) = C.trace • M := by
  ext a b
  simp only [unaryPartialTrace,Matrix.kronecker,Matrix.kroneckerMap_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag_apply,← Finset.mul_sum]
  exact mul_comm _ _

def conditionalOperator (M : Matrix Bool Bool ℂ) (C P : Matrix α α ℂ) : BipartiteMatrix α :=
  Matrix.kronecker (1 : Matrix Bool Bool ℂ) C + Matrix.kronecker M P

theorem kronecker_product (M N : Matrix Bool Bool ℂ) (P Q : Matrix α α ℂ) :
    Matrix.kronecker M P * Matrix.kronecker N Q = Matrix.kronecker (M*N) (P*Q) := by
  exact (Matrix.mul_kronecker_mul M N P Q).symm

/-- Taking the physical-space partial trace of the commutator isolates the
axis commutator times the overlap of the two ancillary projections. -/
theorem conditional_commutator_partial_trace (M N : Matrix Bool Bool ℂ)
    (C P D Q : Matrix α α ℂ) :
    unaryPartialTrace (conditionalOperator M C P * conditionalOperator N D Q -
      conditionalOperator N D Q * conditionalOperator M C P) =
      (P*Q).trace • (M*N-N*M) := by
  simp only [conditionalOperator,Matrix.mul_add,Matrix.add_mul,kronecker_product,
    Matrix.one_mul,Matrix.mul_one,unaryPartialTrace_sub,unaryPartialTrace_add,
    unaryPartialTrace_kronecker]
  rw [Matrix.trace_mul_comm D C,Matrix.trace_mul_comm Q C,
    Matrix.trace_mul_comm D P,Matrix.trace_mul_comm Q P]
  module

/-- Zero trace overlap of orthogonal projections means genuinely orthogonal
supports, by the Hilbert-Schmidt Gram norm. -/
theorem projection_mul_zero_of_trace_zero (P Q : Matrix α α ℂ)
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (hPP : P*P=P) (hQQ : Q*Q=Q)
    (ht : (P*Q).trace = 0) : P*Q = 0 := by
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  calc
    ((P*Q).conjTranspose*(P*Q)).trace = (Q*(P*P)*Q).trace := by
      rw [Matrix.conjTranspose_mul,hP.eq,hQ.eq]
      simp only [Matrix.mul_assoc]
    _ = (Q*P*Q).trace := by rw [hPP]
    _ = (P*Q*Q).trace := by rw [Matrix.mul_assoc,Matrix.trace_mul_comm Q (P*Q)]
    _ = 0 := by rw [Matrix.mul_assoc,hQQ,ht]

/-- Distinct noncommuting axes of commuting conditional actions have
orthogonal ancillary supports. Both product orders are derived. -/
theorem noncommuting_axes_orthogonal_supports (M N : Matrix Bool Bool ℂ)
    (C P D Q : Matrix α α ℂ)
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (hPP : P*P=P) (hQQ : Q*Q=Q)
    (haxis : M*N ≠ N*M)
    (hc : conditionalOperator M C P * conditionalOperator N D Q =
      conditionalOperator N D Q * conditionalOperator M C P) :
    P*Q = 0 ∧ Q*P = 0 := by
  have he := conditional_commutator_partial_trace M N C P D Q
  rw [sub_eq_zero.mpr hc,unaryPartialTrace_zero] at he
  have ht : (P*Q).trace = 0 := (smul_eq_zero.mp he.symm).resolve_right (sub_ne_zero.mpr haxis)
  have hpq := projection_mul_zero_of_trace_zero P Q hP hQ hPP hQQ ht
  refine ⟨hpq,?_⟩
  simpa only [Matrix.conjTranspose_mul,hP.eq,hQ.eq,Matrix.conjTranspose_zero] using
    congrArg Matrix.conjTranspose hpq

theorem kronecker_right_zero_of_left_nonzero (M : Matrix Bool Bool ℂ)
    (C : Matrix α α ℂ) (hM : M ≠ 0) (hz : Matrix.kronecker M C = 0) : C = 0 := by
  obtain ⟨a,b,hab⟩ : ∃ a b, M a b ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hM (by ext a b; exact hn a b)
  ext s t
  have h := congrArg (fun A : BipartiteMatrix α => A (a,s) (b,t)) hz
  change M a b * C s t = 0 at h
  exact (mul_eq_zero.mp h).resolve_left hab

theorem tensor_three_term_commutator (M N : Matrix Bool Bool ℂ) (C X Y : Matrix α α ℂ) :
    localOutput M * (Matrix.kronecker (1 : Matrix Bool Bool ℂ) C + Matrix.kronecker M X + Matrix.kronecker N Y) -
      (Matrix.kronecker (1 : Matrix Bool Bool ℂ) C + Matrix.kronecker M X + Matrix.kronecker N Y) * localOutput M =
      Matrix.kronecker (M*N-N*M) Y := by
  simp only [localOutput,Matrix.mul_add,Matrix.add_mul,kronecker_product,
    Matrix.one_mul,Matrix.mul_one]
  ext ⟨a,s⟩ ⟨b,t⟩
  simp only [Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.add_apply,Matrix.sub_apply]
  ring

/-- The noncommuting two-axis tensor coefficients are genuinely independent.
This avoids a separate Pauli-coordinate or Bloch-vector independence premise. -/
theorem noncommuting_tensor_coefficients (M N : Matrix Bool Bool ℂ) (C X Y : Matrix α α ℂ)
    (hMN : M*N ≠ N*M)
    (hz : Matrix.kronecker (1 : Matrix Bool Bool ℂ) C + Matrix.kronecker M X + Matrix.kronecker N Y = 0) :
    C=0 ∧ X=0 ∧ Y=0 := by
  have extract (M N : Matrix Bool Bool ℂ) (C X Y : Matrix α α ℂ)
      (hMN : M*N ≠ N*M)
      (hz : Matrix.kronecker (1 : Matrix Bool Bool ℂ) C + Matrix.kronecker M X + Matrix.kronecker N Y = 0) : Y=0 := by
    apply kronecker_right_zero_of_left_nonzero (M*N-N*M) Y (sub_ne_zero.mpr hMN)
    have he := tensor_three_term_commutator M N C X Y
    rw [hz,Matrix.mul_zero,Matrix.zero_mul,sub_self] at he
    exact he.symm
  have hy := extract M N C X Y hMN hz
  have hx := extract N M C Y X (Ne.symm hMN) (by simpa only [add_assoc,add_comm,add_left_comm] using hz)
  have hc : C=0 := by
    apply kronecker_right_zero_of_left_nonzero 1 C one_ne_zero
    simpa [hx,hy] using hz
  exact ⟨hc,hx,hy⟩

/-- Once the positive overlaps vanish, the original full commutator derives
all three cross-class commutations, not only orthogonality of supports. -/
theorem noncommuting_axes_cross_commutations (M N : Matrix Bool Bool ℂ)
    (C P D Q : Matrix α α ℂ)
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (hPP : P*P=P) (hQQ : Q*Q=Q)
    (haxis : M*N ≠ N*M)
    (hc : conditionalOperator M C P * conditionalOperator N D Q =
      conditionalOperator N D Q * conditionalOperator M C P) :
    P*Q=0 ∧ Q*P=0 ∧ C*D=D*C ∧ P*D=D*P ∧ C*Q=Q*C := by
  obtain ⟨hpq,hqp⟩ := noncommuting_axes_orthogonal_supports M N C P D Q hP hQ hPP hQQ haxis hc
  have he : Matrix.kronecker (1 : Matrix Bool Bool ℂ) (C*D-D*C) +
      Matrix.kronecker M (P*D-D*P) + Matrix.kronecker N (C*Q-Q*C) = 0 := by
    have h := sub_eq_zero.mpr hc
    simp only [conditionalOperator,Matrix.mul_add,Matrix.add_mul,kronecker_product,
      Matrix.one_mul,Matrix.mul_one,hpq,hqp] at h
    convert h using 1
    ext ⟨a,s⟩ ⟨b,t⟩
    simp only [Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.zero_apply,mul_zero]
    ring
  obtain ⟨hcd,hpd,hcq⟩ := noncommuting_tensor_coefficients M N _ _ _ haxis he
  exact ⟨hpq,hqp,sub_eq_zero.mp hcd,sub_eq_zero.mp hpd,sub_eq_zero.mp hcq⟩

end AmplitudeNorm.CoherentControlRecovery
