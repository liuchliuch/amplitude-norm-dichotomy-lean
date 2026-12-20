import AmplitudeNorm.PauliGeneratorClosure
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Trace and commutation facts for the literal Pauli group. These are the
finite matrix foundations for stabilizer states, independent of Clifford columns. -/
noncomputable section
namespace AmplitudeNorm.CompactStabilizer
open PauliCentralizer PauliAlgebra CliffordStabilizers
variable {n : ℕ}

theorem sign_symm (a b : Bits n) : sign a b = sign b a := by
  unfold sign
  congr 1
  funext i
  rw [Bool.and_comm]

theorem trace_pauli (a b : Bits n) (k : Fin 4) :
    (pauliMatrix a b k).trace =
      if a = (fun _ => false) ∧ b = (fun _ => false)
      then Complex.I ^ k.val * (2 : ℂ)^n else 0 := by
  classical
  by_cases ha : a = fun _ => false
  · subst a
    rw [pauli_eq_XZ, X_zero, Matrix.one_mul, Matrix.trace_smul]
    have he : (Z b).trace = if b = (fun _ => false) then (2 : ℂ)^n else 0 := by
      unfold Matrix.trace
      simp only [Matrix.diag_apply, Z_apply, ite_true]
      simp_rw [sign_symm b]
      exact sum_character b
    rw [he]
    split_ifs <;> simp_all
  · have hn (x : Bits n) : x ≠ xorBits a x := by
      intro h
      apply ha
      funext i
      have hi := congrFun h i
      change x i = Bool.xor (a i) (x i) at hi
      cases hai : a i
      · rfl
      · cases hx : x i <;> simp only [hai,hx,Bool.true_xor,Bool.not_false,Bool.not_true,Bool.false_eq_true,Bool.true_eq_false] at hi
    rw [if_neg (fun h => ha h.1)]
    unfold Matrix.trace
    apply Finset.sum_eq_zero
    intro x hx
    change Complex.I ^ k.val * sign b x * (if x = xorBits a x then 1 else 0) = 0
    rw [if_neg (hn x),mul_zero]

theorem scalar_of_trace_ne_zero {P : QMatrix n} (hP : IsPauli P) (ht : P.trace ≠ 0) :
    ∃ c : ℂ, P = c • (1 : QMatrix n) := by
  obtain ⟨a,b,k,rfl⟩ := hP
  have hab : a = (fun _ => false) ∧ b = (fun _ => false) := by
    by_contra h
    exact ht (by rw [trace_pauli, if_neg h])
  rcases hab with ⟨rfl,rfl⟩
  exact ⟨Complex.I ^ k.val,by rw [pauli_eq_XZ,X_zero,Z_zero,Matrix.one_mul]⟩

theorem commute_or_anticommute {P Q : QMatrix n} (hP : IsPauli P) (hQ : IsPauli Q) :
    P*Q=Q*P ∨ P*Q=-(Q*P) := by
  obtain ⟨a,b,k,rfl⟩ := hP
  obtain ⟨c,d,l,rfl⟩ := hQ
  simp only [pauli_eq_XZ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, XZ_mul]
  rw [xorBits_comm c a, xorBits_comm d b]
  rcases sign_eq_one_or_neg_one b c with h | h <;>
    rcases sign_eq_one_or_neg_one d a with j | j
  · left; rw [h,j]; congr 1; ring
  · right; rw [h,j]; module
  · right; rw [h,j]; module
  · left; rw [h,j]; congr 1; ring

theorem hermitian_square {P : QMatrix n} (hP : IsPauli P) (hh : P.conjTranspose=P) :
    P*P=1 := by simpa only [hh] using left_unitary hP

theorem trace_hermitian_pauli {P : QMatrix n} (hP : IsPauli P) (hh : P.conjTranspose=P)
    (hp : P ≠ 1) (hm : P ≠ -1) : P.trace=0 := by
  by_contra ht
  obtain ⟨c,hc⟩ := scalar_of_trace_ne_zero hP ht
  have hs := hermitian_square hP hh
  rw [hc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul] at hs
  have he := congrArg (fun M : QMatrix n => M (fun _=>false) (fun _=>false)) hs
  simp only [Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul, mul_one] at he
  have hz : (c-1)*(c+1)=0 := by linear_combination he
  rcases mul_eq_zero.mp hz with h | h
  · exact hp (by rw [hc,sub_eq_zero.mp h,one_smul])
  · exact hm (by rw [hc,eq_neg_of_add_eq_zero_left h,neg_one_smul])

end AmplitudeNorm.CompactStabilizer
