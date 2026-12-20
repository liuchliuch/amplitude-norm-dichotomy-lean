import AmplitudeNorm.CompactRecoveryPureSplit
import AmplitudeNorm.SharedRailBracket

/-! Literal tensor closure for finite signed-Pauli stabilizer states. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer PauliCentralizer PauliAlgebra CircuitTensor GadgetTensor
open CircuitUnitarity CliffordPlacement SharedRailBracket CompactUnary
variable {m n : ℕ}

def stateTensor (v : Bits m → ℂ) (w : Bits n → ℂ) : Bits (m+n) → ℂ :=
  fun x => v (x ∘ left m n) * w (x ∘ right m n)

theorem matrixTensor_eq_lifts (A : QMatrix m) (B : QMatrix n) :
    matrixTensor A B = liftMatrix (right m n) B * liftMatrix (left m n) A := by
  ext y x
  have h := lift_parallel_entry A B (x ∘ left m n) (y ∘ left m n)
    (x ∘ right m n) (y ∘ right m n)
  simpa only [join_split, matrixTensor] using h.symm

theorem matrixTensor_pauli {A : QMatrix m} {B : QMatrix n}
    (ha : IsPauli A) (hb : IsPauli B) : IsPauli (matrixTensor A B) := by
  rw [matrixTensor_eq_lifts]
  exact mul_isPauli (lift_isPauli _ hb) (lift_isPauli _ ha)

theorem matrixTensor_one : matrixTensor (1 : QMatrix m) (1 : QMatrix n) = 1 := by
  rw [matrixTensor_eq_lifts, lift_one, lift_one, Matrix.one_mul]

theorem matrixTensor_trace (A : QMatrix m) (B : QMatrix n) :
    (matrixTensor A B).trace = A.trace * B.trace := by
  unfold Matrix.trace
  rw [sum_bits_join]
  simp only [Matrix.diag_apply, matrixTensor, join_left, join_right]
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem matrixTensor_mulVec (A : QMatrix m) (B : QMatrix n)
    (v : Bits m → ℂ) (w : Bits n → ℂ) :
    (matrixTensor A B).mulVec (stateTensor v w) = stateTensor (A.mulVec v) (B.mulVec w) := by
  ext x
  simp only [Matrix.mulVec, dotProduct, stateTensor, matrixTensor]
  rw [sum_bits_join]
  simp only [join_left, join_right, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem normalized_stateTensor (v : Bits m → ℂ) (w : Bits n → ℂ)
    (hv : IsNormalized v) (hw : IsNormalized w) : IsNormalized (stateTensor v w) := by
  unfold IsNormalized
  rw [← (joinEquiv m n).sum_comp, Fintype.sum_prod_type]
  simp only [joinEquiv, Equiv.coe_fn_mk, stateTensor, join_left, join_right, Complex.normSq_mul]
  rw [← Finset.sum_mul_sum, hv, hw]
  norm_num

/-- Trace orthogonality proves tensor factor uniqueness inside signed
stabilizer groups; no independence or Pauli-dimension axiom is needed. -/
theorem tensor_group_eq_one (S : SignedGroup m) (T : SignedGroup n)
    {A : QMatrix m} {B : QMatrix n} (ha : A ∈ S.carrier) (hb : B ∈ T.carrier)
    (he : matrixTensor A B = 1) : A = 1 ∧ B = 1 := by
  classical
  have ht := congrArg Matrix.trace he
  rw [matrixTensor_trace, S.trace_member ha, T.trace_member hb] at ht
  have hn : (1 : QMatrix (m+n)).trace ≠ 0 := by
    simp [Matrix.trace_one, Fintype.card_fun]
  constructor
  · by_contra h
    rw [if_neg h, zero_mul] at ht
    exact hn ht.symm
  · by_contra h
    rw [if_neg h, mul_zero] at ht
    exact hn ht.symm

theorem tensor_group_injective (S : SignedGroup m) (T : SignedGroup n) :
    Set.InjOn (fun p : QMatrix m × QMatrix n => matrixTensor p.1 p.2)
      (↑(S.carrier ×ˢ T.carrier) : Set (QMatrix m × QMatrix n)) := by
  rintro ⟨A,B⟩ hab ⟨C,D⟩ hcd he
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
  have he' := congrArg (· * matrixTensor C D) he
  simp only [matrixTensor_mul, S.square hc, T.square hd, matrixTensor_one] at he'
  obtain ⟨hac,hbd⟩ := tensor_group_eq_one S T (S.mul_mem A ha C hc) (T.mul_mem B hb D hd) he'
  have hac' := congrArg (· * C) hac
  have hbd' := congrArg (· * D) hbd
  simp only [Matrix.mul_assoc, S.square hc, Matrix.mul_one, Matrix.one_mul] at hac'
  simp only [Matrix.mul_assoc, T.square hd, Matrix.mul_one, Matrix.one_mul] at hbd'
  exact Prod.ext hac' hbd'

/-- Tensor products of normalized stabilizer states are stabilizer states,
with an explicit product carrier and exact cardinality. -/
theorem stabilizer_stateTensor (v : Bits m → ℂ) (w : Bits n → ℂ)
    (hv : IsStabilizerState v) (hw : IsStabilizerState w) :
    IsStabilizerState (stateTensor v w) := by
  classical
  obtain ⟨hnv,S,hS,hSv⟩ := hv
  obtain ⟨hnw,T,hT,hTw⟩ := hw
  let C := (S.carrier ×ˢ T.carrier).image (fun p => matrixTensor p.1 p.2)
  have hnorm := normalized_stateTensor v w hnv hnw
  have hfix : ∀ P ∈ C, P.mulVec (stateTensor v w) = stateTensor v w := by
    intro P hP
    obtain ⟨⟨A,B⟩, hab, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    rw [matrixTensor_mulVec, hSv A ha, hTw B hb]
  let U : SignedGroup (m+n) := {
    carrier := C
    one_mem := Finset.mem_image.mpr ⟨(1,1), Finset.mem_product.mpr ⟨S.one_mem,T.one_mem⟩, matrixTensor_one⟩
    mul_mem := by
      intro P hP Q hQ
      obtain ⟨⟨A,B⟩, hab, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨⟨D,E⟩, hde, rfl⟩ := Finset.mem_image.mp hQ
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      obtain ⟨hd,he⟩ := Finset.mem_product.mp hde
      exact Finset.mem_image.mpr ⟨(A*D,B*E),
        Finset.mem_product.mpr ⟨S.mul_mem A ha D hd,T.mul_mem B hb E he⟩,
        (matrixTensor_mul A D B E).symm⟩
    pauli := by
      intro P hP
      obtain ⟨⟨A,B⟩, hab, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      exact matrixTensor_pauli (S.pauli A ha) (T.pauli B hb)
    hermitian := by
      intro P hP
      obtain ⟨⟨A,B⟩, hab, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      rw [matrixTensor_conjTranspose, S.hermitian A ha, T.hermitian B hb]
    minus_one_not_mem := by
      intro h
      have he := hfix _ h
      rw [Matrix.neg_mulVec, Matrix.one_mulVec] at he
      apply normalized_ne_zero hnorm
      funext x
      have hx := congrFun he x
      change -stateTensor v w x = stateTensor v w x at hx
      change stateTensor v w x = 0
      linear_combination -hx / 2 }
  refine ⟨hnorm,U,?_,hfix⟩
  change C.card = 2^(m+n)
  rw [Finset.card_image_iff.mpr (tensor_group_injective S T), Finset.card_product, hS, hT, pow_add]

end AmplitudeNorm.CompactRecovery
