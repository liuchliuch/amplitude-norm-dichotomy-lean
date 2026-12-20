import AmplitudeNorm.DualRailResource
import AmplitudeNorm.CountingReferenceGates

/-! The fixed primitive family used by the resource criterion. These matrices
are targets for actual resource extraction, not extra physical gates. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.ResourcePrimitives
open BooleanResources CountingReferenceGates DualRailResource

inductive Primitive where
  | hadamard | bitFlip | phase | copy | andGate | xorGate
  deriving DecidableEq, Fintype

def shape : Primitive → Shape
  | .hadamard | .bitFlip | .phase => .unary
  | .copy => .copy
  | .andGate | .xorGate => .binary

def copyBits (x : Bits 1) : Bits 2 := ![x 0,x 0]
def andBits (x : Bits 2) : Bits 1 := ![x 0 && x 1]
def xorBits (x : Bits 2) : Bits 1 := ![Bool.xor (x 0) (x 1)]

def matrix (P : Primitive) : Operator (shape P) :=
  match P with
  | .hadamard => CountingReferenceGates.hadamard
  | .bitFlip => functionMatrix bitX
  | .phase => phaseZ
  | .copy => functionMatrix copyBits
  | .andGate => functionMatrix andBits
  | .xorGate => functionMatrix xorBits

theorem matrix_algebraic (P : Primitive) (y : Bits (shape P).outputs)
    (x : Bits (shape P).inputs) : IsAlgebraic ℚ (matrix P y x) := by
  classical
  cases P with
  | hadamard => exact CountingReferenceGates.matrix_algebraic 0 y x
  | bitFlip => exact CountingReferenceGates.matrix_algebraic 2 y x
  | phase => exact CountingReferenceGates.matrix_algebraic 4 y x
  | copy =>
    simp only [matrix, functionMatrix]
    split_ifs <;> first | exact isAlgebraic_one | exact isAlgebraic_zero
  | andGate =>
    simp only [matrix, functionMatrix]
    split_ifs <;> first | exact isAlgebraic_one | exact isAlgebraic_zero
  | xorGate =>
    simp only [matrix, functionMatrix]
    split_ifs <;> first | exact isAlgebraic_one | exact isAlgebraic_zero

theorem matrix_real (P : Primitive) (y : Bits (shape P).outputs)
    (x : Bits (shape P).inputs) : (matrix P y x).im = 0 := by
  classical
  cases P <;> simp [matrix, functionMatrix, phaseZ, Matrix.diagonal_apply,
    hadamard, boolH, hscale, Matrix.submatrix_apply] <;> split_ifs <;> simp

theorem functionMatrix_ne_zero {α β : Type*} [Nonempty α] (f : α → β) :
    functionMatrix f ≠ 0 := by
  classical
  intro h
  let x : α := Classical.choice inferInstance
  have he := congrFun (congrFun h (f x)) x
  simp [functionMatrix] at he

theorem matrix_ne_zero (P : Primitive) : matrix P ≠ 0 := by
  cases P with
  | hadamard =>
    intro h
    have he := congrFun (congrFun h (fun _ => false)) (fun _ => false)
    exact hscale_ne_zero (by simpa [matrix] using he)
  | bitFlip => exact functionMatrix_ne_zero _
  | phase =>
    intro h
    have he := congrFun (congrFun h (fun _ => false)) (fun _ => false)
    change phaseZ (fun _ => false) (fun _ => false) = 0 at he
    rw [phaseZ, Matrix.diagonal_apply_eq] at he
    norm_num at he
  | copy => exact functionMatrix_ne_zero _
  | andGate => exact functionMatrix_ne_zero _
  | xorGate => exact functionMatrix_ne_zero _

theorem functionMatrix_sum_norm_sq {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) : (∑ y, ∑ x, ‖functionMatrix f y x‖^2) = (Fintype.card α : ℝ) := by
  classical
  have he (y : β) (x : α) : ‖functionMatrix f y x‖^2 =
      if y = f x then (1 : ℝ) else 0 := by
    by_cases h : y = f x <;> simp [functionMatrix,h]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp

theorem hscale_norm_sq : ‖hscale‖^2 = (1/2 : ℝ) := by
  have h := congrArg norm hscale_square
  norm_num [norm_mul, ← pow_two] at h
  exact h

theorem frobenius_sq (P : Primitive) :
    (frobenius (shape P) (matrix P))^2 = (2 : ℝ)^(shape P).inputs := by
  rw [DualRailResource.frobenius, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  change (∑ y, ∑ x, ‖matrix P y x‖^2) = _
  cases P with
  | hadamard =>
    have hnorm (y x : Bits 1) : ‖hadamard y x‖^2 = (1/2 : ℝ) := by
      rw [hadamard_apply]
      split_ifs <;> simpa only [norm_neg] using hscale_norm_sq
    change (∑ y : Bits 1, ∑ x : Bits 1, ‖hadamard y x‖^2) = 2^1
    simp only [hnorm]
    norm_num [Bits]
  | phase =>
    have hnorm (y x : Bits 1) : ‖phaseZ y x‖^2 = if y = x then (1 : ℝ) else 0 := by
      by_cases h : y = x
      · subst y
        cases hx : x 0 <;> simp [phaseZ, hx]
      · simp [phaseZ, Matrix.diagonal_apply, h]
    change (∑ y : Bits 1, ∑ x : Bits 1, ‖phaseZ y x‖^2) = 2^1
    simp only [hnorm]
    norm_num [Bits]
  | bitFlip => simpa [matrix, shape, Shape.inputs, Bits, Nat.cast_ofNat] using functionMatrix_sum_norm_sq bitX
  | copy => simpa [matrix, shape, Shape.inputs, Bits, Nat.cast_ofNat] using functionMatrix_sum_norm_sq copyBits
  | andGate =>
    have h := functionMatrix_sum_norm_sq andBits
    norm_num [Bits] at h
    simpa only [matrix, shape, Shape.inputs, pow_two, show (2 : ℝ)*2 = 4 by norm_num] using h
  | xorGate =>
    have h := functionMatrix_sum_norm_sq xorBits
    norm_num [Bits] at h
    simpa only [matrix, shape, Shape.inputs, pow_two, show (2 : ℝ)*2 = 4 by norm_num] using h

theorem frobenius_le_two (P : Primitive) : frobenius (shape P) (matrix P) ≤ 2 := by
  have h := frobenius_sq P
  cases P <;> norm_num [shape, Shape.inputs] at h <;> nlinarith

end AmplitudeNorm.ResourcePrimitives
