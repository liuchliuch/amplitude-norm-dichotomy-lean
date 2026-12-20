import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-! Pure matrix algebra for the positive conditional local action lemma.
This file does not establish the preceding transition/spectral-block reduction. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlResumeConditional
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positive conditional projection `(A - B) / 2`. -/
def conditionalProjection (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (A - B)

/-- The complementary Hermitian action `(A + B) / 2`. -/
def conditionalComplement (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (A + B)

theorem conditional_product (A B : Matrix ι ι ℂ)
    (hcross : (1 - A) * (1 + B) = 0) : A * B = 1 + B - A := by
  calc
    A * B = (1 + B - A) - (1 - A) * (1 + B) := by noncomm_ring
    _ = 1 + B - A := by rw [hcross, sub_zero]

theorem conditional_reverse_product (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hcross : (1 - A) * (1 + B) = 0) : B * A = 1 + B - A := by
  have h := congrArg Matrix.conjTranspose (conditional_product A B hcross)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_add, Matrix.conjTranspose_one, hA.eq, hB.eq] using h

omit [Fintype ι] [DecidableEq ι] in
theorem conditionalProjection_hermitian (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (conditionalProjection A B).IsHermitian := by
  exact (hA.sub hB).smul (by simp [IsSelfAdjoint])

omit [Fintype ι] [DecidableEq ι] in
theorem conditionalComplement_hermitian (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (conditionalComplement A B).IsHermitian := by
  exact (hA.add hB).smul (by simp [IsSelfAdjoint])

theorem conditionalProjection_sq (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAA : A * A = 1) (hBB : B * B = 1)
    (hcross : (1 - A) * (1 + B) = 0) :
    conditionalProjection A B * conditionalProjection A B = conditionalProjection A B := by
  have hab := conditional_product A B hcross
  have hba := conditional_reverse_product A B hA hB hcross
  simp only [conditionalProjection, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sub_mul, Matrix.mul_sub, hAA, hBB, hab, hba]
  module

/-- Positivity follows from the Gram identity `Pᴴ P = P`, not from a separate
positivity assumption on the original involutions. -/
theorem conditionalProjection_posSemidef (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAA : A * A = 1) (hBB : B * B = 1)
    (hcross : (1 - A) * (1 + B) = 0) :
    (conditionalProjection A B).PosSemidef := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self (conditionalProjection A B)
  simpa only [(conditionalProjection_hermitian A B hA hB).eq,
    conditionalProjection_sq A B hA hB hAA hBB hcross] using hp

theorem conditionalComplement_mul_projection (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAA : A * A = 1) (hBB : B * B = 1)
    (hcross : (1 - A) * (1 + B) = 0) :
    conditionalComplement A B * conditionalProjection A B = 0 := by
  have hab := conditional_product A B hcross
  have hba := conditional_reverse_product A B hA hB hcross
  simp only [conditionalComplement, conditionalProjection, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, hAA, hBB, hab, hba]
  module

theorem conditionalProjection_mul_complement (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAA : A * A = 1) (hBB : B * B = 1)
    (hcross : (1 - A) * (1 + B) = 0) :
    conditionalProjection A B * conditionalComplement A B = 0 := by
  have h := congrArg Matrix.conjTranspose
    (conditionalComplement_mul_projection A B hA hB hAA hBB hcross)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
    (conditionalProjection_hermitian A B hA hB).eq,
    (conditionalComplement_hermitian A B hA hB).eq] using h

theorem conditionalComplement_sq (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAA : A * A = 1) (hBB : B * B = 1)
    (hcross : (1 - A) * (1 + B) = 0) :
    conditionalComplement A B * conditionalComplement A B =
      1 - conditionalProjection A B := by
  have hab := conditional_product A B hcross
  have hba := conditional_reverse_product A B hA hB hcross
  simp only [conditionalComplement, conditionalProjection, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hAA, hBB, hab, hba]
  module

/-- All algebraic and positivity conclusions of the conditional-action lemma,
once its two Hermitian involution blocks and vanishing cross block are known. -/
theorem positive_conditional_action (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAA : A * A = 1) (hBB : B * B = 1)
    (hcross : (1 - A) * (1 + B) = 0) :
    (conditionalProjection A B).IsHermitian ∧
    conditionalProjection A B * conditionalProjection A B = conditionalProjection A B ∧
    (conditionalProjection A B).PosSemidef ∧
    (conditionalComplement A B).IsHermitian ∧
    conditionalComplement A B * conditionalProjection A B = 0 ∧
    conditionalProjection A B * conditionalComplement A B = 0 ∧
    conditionalComplement A B * conditionalComplement A B =
      1 - conditionalProjection A B :=
  ⟨conditionalProjection_hermitian A B hA hB,
    conditionalProjection_sq A B hA hB hAA hBB hcross,
    conditionalProjection_posSemidef A B hA hB hAA hBB hcross,
    conditionalComplement_hermitian A B hA hB,
    conditionalComplement_mul_projection A B hA hB hAA hBB hcross,
    conditionalProjection_mul_complement A B hA hB hAA hBB hcross,
    conditionalComplement_sq A B hA hB hAA hBB hcross⟩

omit [Fintype ι] [DecidableEq ι] in
theorem conditional_reconstruct_left (A B : Matrix ι ι ℂ) :
    conditionalComplement A B + conditionalProjection A B = A := by
  unfold conditionalComplement conditionalProjection
  module

omit [Fintype ι] [DecidableEq ι] in
theorem conditional_reconstruct_right (A B : Matrix ι ι ℂ) :
    conditionalComplement A B - conditionalProjection A B = B := by
  unfold conditionalComplement conditionalProjection
  module

omit [Fintype ι] [DecidableEq ι] in
theorem conditionalProjection_self (A : Matrix ι ι ℂ) :
    conditionalProjection A A = 0 := by
  simp [conditionalProjection]

omit [Fintype ι] [DecidableEq ι] in
theorem conditionalComplement_self (A : Matrix ι ι ℂ) :
    conditionalComplement A A = A := by
  unfold conditionalComplement
  module

omit [Fintype ι] [DecidableEq ι] in
/-- The block diagonal operator is exactly its common action plus its signed
conditional projection. The conclusion is an operator identity. -/
theorem conditional_block_decomposition (A B : Matrix ι ι ℂ) :
    Matrix.fromBlocks A (0 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ) B =
      Matrix.fromBlocks (conditionalComplement A B) 0 0 (conditionalComplement A B) +
      Matrix.fromBlocks (conditionalProjection A B) 0 0 (-conditionalProjection A B) := by
  rw [Matrix.fromBlocks_add]
  rw [conditional_reconstruct_left, ← sub_eq_add_neg, conditional_reconstruct_right]
  simp

/-- The positive conditional part is an orthogonal projection in Mathlib's
star-algebraic sense as well as a Hermitian positive semidefinite matrix. -/
theorem conditionalProjection_isStarProjection (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAA : A * A = 1) (hBB : B * B = 1)
    (hcross : (1 - A) * (1 + B) = 0) :
    IsStarProjection (conditionalProjection A B) := by
  refine ⟨conditionalProjection_sq A B hA hB hAA hBB hcross, ?_⟩
  exact (conditionalProjection_hermitian A B hA hB).eq

/-- Computational output-axis observable, with the `false` coordinate positive. -/
def outputZ : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun b => if b then -1 else 1)

/-- A block diagonal operator on one unary output and all remaining outputs. -/
def unaryBlockDiagonal (A B : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  fun x y => if x.1 = y.1 then (if x.1 then B x.2 y.2 else A x.2 y.2) else 0

omit [Fintype ι] [DecidableEq ι] in
/-- The exact `I ⊗ C + Z ⊗ P` identity in the product indexing used for a
single output position. No positivity or involution hypotheses are needed. -/
theorem conditional_kronecker_decomposition (A B : Matrix ι ι ℂ) :
    unaryBlockDiagonal A B =
      Matrix.kronecker (1 : Matrix Bool Bool ℂ) (conditionalComplement A B) +
      Matrix.kronecker outputZ (conditionalProjection A B) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;>
    simp [unaryBlockDiagonal, outputZ, conditionalComplement, conditionalProjection] <;> ring

/-- Finite block form of the positive conditional local action, including
positivity and both orthogonality identities. This isolates the final algebra
from the paper's preceding transition and spectral-subspace arguments. -/
theorem exists_positive_conditional_local_action (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAA : A * A = 1) (hBB : B * B = 1)
    (hcross : (1 - A) * (1 + B) = 0) :
    ∃ C P : Matrix ι ι ℂ,
      unaryBlockDiagonal A B =
        Matrix.kronecker (1 : Matrix Bool Bool ℂ) C + Matrix.kronecker outputZ P ∧
      C.IsHermitian ∧ IsStarProjection P ∧ P.PosSemidef ∧
      C * P = 0 ∧ P * C = 0 ∧ C * C = 1 - P := by
  refine ⟨conditionalComplement A B, conditionalProjection A B,
    conditional_kronecker_decomposition A B, conditionalComplement_hermitian A B hA hB,
    conditionalProjection_isStarProjection A B hA hB hAA hBB hcross,
    conditionalProjection_posSemidef A B hA hB hAA hBB hcross,
    conditionalComplement_mul_projection A B hA hB hAA hBB hcross,
    conditionalProjection_mul_complement A B hA hB hAA hBB hcross,
    conditionalComplement_sq A B hA hB hAA hBB hcross⟩


end AmplitudeNorm.CoherentControlResumeConditional
