import AmplitudeNorm.BooleanResources
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral

/-! The literal fixed real counting library H, Toffoli, X, CNOT, Z. -/
noncomputable section
namespace AmplitudeNorm.CountingReferenceGates
open BooleanResources

def bitX (x : Bits 1) : Bits 1 := ![!x 0]
def bitCNOT (x : Bits 2) : Bits 2 := ![x 0, Bool.xor (x 0) (x 1)]
def bitToffoli (x : Bits 3) : Bits 3 := ![x 0, x 1, Bool.xor (x 0 && x 1) (x 2)]

 theorem bitX_involutive : Function.Involutive bitX := by
  intro x; funext i; fin_cases i; simp [bitX]
 theorem bitCNOT_involutive : Function.Involutive bitCNOT := by
  intro x; funext i; fin_cases i <;> simp [bitCNOT]
 theorem bitToffoli_involutive : Function.Involutive bitToffoli := by
  intro x; funext i; fin_cases i <;> simp [bitToffoli]

 theorem functionMatrix_id {α : Type*} [DecidableEq α] :
    functionMatrix (id : α → α) = (1 : Matrix α α ℂ) := by
  ext y x; simp [functionMatrix, Matrix.one_apply]

 theorem functionMatrix_adjoint {α : Type*} [Fintype α]
    (f : α → α) (hf : Function.Involutive f) :
    (functionMatrix f).conjTranspose = functionMatrix f := by
  classical
  ext y x
  have he : x = f y ↔ y = f x := by
    constructor <;> intro h
    · rw [h, hf]
    · rw [h, hf]
  simp [Matrix.conjTranspose_apply, functionMatrix, he]

 theorem functionMatrix_square {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (hf : Function.Involutive f) :
    functionMatrix f * functionMatrix f = 1 := by
  rw [functionMatrix_comp]
  have he : f ∘ f = id := funext hf
  rw [he, functionMatrix_id]

 theorem functionMatrix_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (hf : Function.Involutive f) :
    (functionMatrix f).conjTranspose * functionMatrix f = 1 ∧
      functionMatrix f * (functionMatrix f).conjTranspose = 1 := by
  rw [functionMatrix_adjoint f hf, functionMatrix_square f hf]
  exact ⟨rfl,rfl⟩

def unaryEquiv : Bits 1 ≃ Bool where
  toFun x := x 0
  invFun b := fun _ => b
  left_inv x := by funext i; fin_cases i; rfl
  right_inv _ := rfl

def hscale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

 theorem hscale_square : hscale * hscale = 1 / 2 := by
  change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = _
  rw [← Complex.ofReal_mul, ← pow_two, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

 theorem hscale_algebraic : IsAlgebraic ℚ hscale := by
  apply IsAlgebraic.of_pow (n := 2) (by omega)
  rw [pow_two, hscale_square]
  have h := isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (1 / 2 : ℚ)
  simpa using h

 def boolH : Matrix Bool Bool ℂ := fun y x => if y && x then -hscale else hscale

 theorem boolH_adjoint : (boolH : Matrix Bool Bool ℂ).conjTranspose = boolH := by
  ext y x; cases y <;> cases x <;> simp [boolH, hscale]

 theorem boolH_square : (boolH : Matrix Bool Bool ℂ) * boolH = 1 := by
  ext y x
  cases y <;> cases x <;> norm_num [Matrix.mul_apply, boolH, hscale_square]

 def hadamard : QMatrix 1 := (boolH : Matrix Bool Bool ℂ).submatrix unaryEquiv unaryEquiv

 theorem hadamard_adjoint : hadamard.conjTranspose = hadamard := by
  rw [hadamard, Matrix.conjTranspose_submatrix, boolH_adjoint]

 theorem hadamard_square : hadamard * hadamard = 1 := by
  rw [hadamard, Matrix.submatrix_mul_equiv, boolH_square]
  ext y x
  simp [Matrix.one_apply, unaryEquiv.injective.eq_iff]

 def phaseZ : QMatrix 1 := Matrix.diagonal (fun x => if x 0 then (-1 : ℂ) else 1)

 theorem phaseZ_adjoint : phaseZ.conjTranspose = phaseZ := by
  ext y x
  by_cases he : y = x
  · subst y; cases hx : x 0 <;> simp [phaseZ, hx]
  · simp [phaseZ, he, Ne.symm he]

 theorem phaseZ_square : phaseZ * phaseZ = 1 := by
  rw [phaseZ, Matrix.diagonal_mul_diagonal]
  ext y x
  by_cases he : y = x
  · subst y; cases hx : x 0 <;> simp [hx]
  · simp [he]

 abbrev arity : Fin 5 → ℕ := ![1, 3, 1, 2, 1]

 def matrix (g : Fin 5) : QMatrix (arity g) :=
  Fin.cases hadamard (Fin.cases (functionMatrix bitToffoli)
    (Fin.cases (functionMatrix bitX) (Fin.cases (functionMatrix bitCNOT)
      (Fin.cases phaseZ (fun i => Fin.elim0 i))))) g

 theorem matrix_algebraic (g : Fin 5) (y x : Bits (arity g)) : IsAlgebraic ℚ (matrix g y x) := by
  fin_cases g
  · change IsAlgebraic ℚ (boolH (unaryEquiv y) (unaryEquiv x))
    unfold boolH
    split_ifs
    · exact hscale_algebraic.neg
    · exact hscale_algebraic
  · change IsAlgebraic ℚ (functionMatrix bitToffoli y x)
    unfold functionMatrix
    split_ifs <;> first | exact isAlgebraic_one | exact isAlgebraic_zero
  · change IsAlgebraic ℚ (functionMatrix bitX y x)
    unfold functionMatrix
    split_ifs <;> first | exact isAlgebraic_one | exact isAlgebraic_zero
  · change IsAlgebraic ℚ (functionMatrix bitCNOT y x)
    unfold functionMatrix
    split_ifs <;> first | exact isAlgebraic_one | exact isAlgebraic_zero
  · change IsAlgebraic ℚ (phaseZ y x)
    change IsAlgebraic ℚ (if y = x then (if y (0 : Fin 1) then (-1 : ℂ) else 1) else 0)
    split_ifs <;> first | exact isAlgebraic_zero | exact isAlgebraic_one | exact isAlgebraic_one.neg

 theorem matrix_unitary (g : Fin 5) :
    (matrix g).conjTranspose * matrix g = 1 ∧ matrix g * (matrix g).conjTranspose = 1 := by
  fin_cases g
  · change hadamard.conjTranspose * hadamard = 1 ∧ hadamard * hadamard.conjTranspose = 1
    rw [hadamard_adjoint, hadamard_square]; exact ⟨rfl,rfl⟩
  · exact functionMatrix_unitary bitToffoli bitToffoli_involutive
  · exact functionMatrix_unitary bitX bitX_involutive
  · exact functionMatrix_unitary bitCNOT bitCNOT_involutive
  · change phaseZ.conjTranspose * phaseZ = 1 ∧ phaseZ * phaseZ.conjTranspose = 1
    rw [phaseZ_adjoint, phaseZ_square]; exact ⟨rfl,rfl⟩

 abbrev library : Library where
  gateCount := 5
  arity := arity
  matrix := matrix
  algebraic := matrix_algebraic
  left_unitary g := (matrix_unitary g).1
  right_unitary g := (matrix_unitary g).2

@[simp] theorem matrix_H : library.matrix 0 = hadamard := rfl
@[simp] theorem matrix_Toffoli : library.matrix 1 = functionMatrix bitToffoli := rfl
@[simp] theorem matrix_X : library.matrix 2 = functionMatrix bitX := rfl
@[simp] theorem matrix_CNOT : library.matrix 3 = functionMatrix bitCNOT := rfl
@[simp] theorem matrix_Z : library.matrix 4 = phaseZ := rfl

@[simp] theorem hadamard_apply (y x : Bits 1) :
    hadamard y x = if y 0 && x 0 then -hscale else hscale := rfl

@[simp] theorem hadamard_zero_column (y : Bits 1) :
    hadamard y (fun _ => false) = hscale := by simp

@[simp] theorem hadamard_zero_row (x : Bits 1) :
    hadamard (fun _ => false) x = hscale := by simp

 theorem hscale_ne_zero : hscale ≠ 0 := by
  intro h
  have := hscale_square
  norm_num [h] at this

 theorem hscale_pow_twice (n : ℕ) : hscale ^ n * hscale ^ n = (1 / 2 : ℂ) ^ n := by
  rw [← mul_pow, hscale_square]

 theorem matrix_selfadjoint (g : Fin 5) : (library.matrix g).conjTranspose = library.matrix g := by
  fin_cases g
  · exact hadamard_adjoint
  · exact functionMatrix_adjoint bitToffoli bitToffoli_involutive
  · exact functionMatrix_adjoint bitX bitX_involutive
  · exact functionMatrix_adjoint bitCNOT bitCNOT_involutive
  · exact phaseZ_adjoint

 theorem matrix_involutive (g : Fin 5) : library.matrix g * library.matrix g = 1 := by
  calc
    _ = (library.matrix g).conjTranspose * library.matrix g := by rw [matrix_selfadjoint]
    _ = 1 := library.left_unitary g

end AmplitudeNorm.CountingReferenceGates
