import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Tactic

/-!
# Literal finite-circuit semantics

This file defines the physical input model in Sections 1–2 of the paper.
It is not a proof of the dichotomy or of the structural control alternative.
A placement is an injection from ordered gate ports to circuit wires. A gadget
is a whole finite circuit with computational basis boundary conditions; its
private width is unrestricted. Neither inverses, sums, nor a change of frame
are constructors for physical circuits.
-/
namespace AmplitudeNorm

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev QMatrix (n : ℕ) := Matrix (Bits n) (Bits n) ℂ

structure Library where
  gateCount : ℕ
  arity : Fin gateCount → ℕ
  matrix : (g : Fin gateCount) → QMatrix (arity g)
  algebraic : ∀ g x y, IsAlgebraic ℚ (matrix g x y)
  left_unitary : ∀ g, (matrix g).conjTranspose * matrix g = 1
  right_unitary : ∀ g, matrix g * (matrix g).conjTranspose = 1

structure PlacedGate (G : Library) (n : ℕ) where
  gate : Fin G.gateCount
  wires : Fin (G.arity gate) ↪ Fin n

noncomputable def PlacedGate.matrix {G : Library} {n : ℕ}
    (p : PlacedGate G n) : QMatrix n :=
  fun y x => if ∀ i, i ∉ Set.range p.wires → y i = x i
    then G.matrix p.gate (y ∘ p.wires) (x ∘ p.wires) else 0

abbrev Circuit (G : Library) (n : ℕ) := List (PlacedGate G n)

noncomputable def Circuit.eval {G : Library} {n : ℕ} : Circuit G n → QMatrix n
  | [] => 1
  | p :: ps => Circuit.eval ps * p.matrix

noncomputable def Circuit.amplitude {G : Library} {n : ℕ}
    (C : Circuit G n) (x y : Bits n) : ℂ := C.eval y x

@[simp] theorem Circuit.eval_nil {G : Library} {n : ℕ} :
    (Circuit.eval ([] : Circuit G n)) = 1 := rfl

@[simp] theorem Circuit.eval_cons {G : Library} {n : ℕ}
    (p : PlacedGate G n) (ps : Circuit G n) :
    Circuit.eval (p :: ps) = Circuit.eval ps * p.matrix := rfl

/-- Execution order is the order of the list, so appending multiplies on the left. -/
theorem Circuit.eval_append {G : Library} {n : ℕ}
    (C D : Circuit G n) : Circuit.eval (C ++ D) = Circuit.eval D * Circuit.eval C := by
  induction C with
  | nil => simp [Circuit.eval]
  | cons p ps ih => simp only [List.cons_append, Circuit.eval_cons, ih, Matrix.mul_assoc]

@[simp] theorem Circuit.amplitude_nil {G : Library} {n : ℕ} (x y : Bits n) :
    Circuit.amplitude ([] : Circuit G n) x y = if y = x then 1 else 0 := by
  classical
  simp [Circuit.amplitude, Circuit.eval, Matrix.one_apply]

/-- Coordinates on open ports replace the corresponding computational basis bits. -/
noncomputable def fillPorts {m n : ℕ} (ports : Fin m ↪ Fin n)
    (fixedBits : Bits n) (input : Bits m) : Bits n := by
  classical
  exact fun i => if h : ∃ j, ports j = i then input (Classical.choose h) else fixedBits i

theorem fillPorts_on_port {m n : ℕ} (ports : Fin m ↪ Fin n)
    (fixedBits : Bits n) (input : Bits m) (j : Fin m) :
    fillPorts ports fixedBits input (ports j) = input j := by
  classical
  simp [fillPorts]

theorem fillPorts_off_port {m n : ℕ} (ports : Fin m ↪ Fin n)
    (fixedBits : Bits n) (input : Bits m) (i : Fin n) (hi : i ∉ Set.range ports) :
    fillPorts ports fixedBits input i = fixedBits i := by
  classical
  simp only [Set.mem_range, not_exists] at hi
  simp [fillPorts, hi]

/-- A physical postselected map, with all postselection at the final boundary.
The total private width can exceed both open boundary widths. -/
structure Gadget (G : Library) (m n : ℕ) where
  width : ℕ
  circuit : Circuit G width
  inputPorts : Fin m ↪ Fin width
  outputPorts : Fin n ↪ Fin width
  initialBits : Bits width
  finalBits : Bits width

noncomputable def Gadget.matrix {G : Library} {m n : ℕ}
    (T : Gadget G m n) : Matrix (Bits n) (Bits m) ℂ :=
  fun y x => T.circuit.amplitude (fillPorts T.inputPorts T.initialBits x)
    (fillPorts T.outputPorts T.finalBits y)

/-- Literal monomiality, not an assumption of efficient classical simulation. -/
def IsMonomial {n : ℕ} (U : QMatrix n) : Prop :=
  (∀ x, ∃! y, U y x ≠ 0) ∧ (∀ y, ∃! x, U y x ≠ 0)

/-- A pure product tensor includes its global scalar, also at zero wires. -/
def IsProductVector {n : ℕ} (v : Bits n → ℂ) : Prop :=
  ∃ c : ℂ, ∃ factors : Fin n → Bool → ℂ, ∀ x, v x = c * ∏ i, factors i (x i)

def IsNormalized {n : ℕ} (v : Bits n → ℂ) : Prop :=
  ∑ x, Complex.normSq (v x) = 1

def IsProductPreserving {n : ℕ} (U : QMatrix n) : Prop :=
  ∀ v : Bits n → ℂ, IsProductVector v → IsNormalized v →
    IsProductVector (U.mulVec v)

noncomputable def pauliMatrix {n : ℕ} (a b : Bits n) (phase : Fin 4) : QMatrix n :=
  fun y x => Complex.I ^ phase.val * (∏ i, if b i && x i then (-1 : ℂ) else 1) *
    if y = (fun i => Bool.xor (a i) (x i)) then 1 else 0

def IsPauli {n : ℕ} (P : QMatrix n) : Prop :=
  ∃ a b : Bits n, ∃ phase : Fin 4, P = pauliMatrix a b phase

/-- Both conjugation directions are explicit, so this means normalization. -/
def IsClifford {n : ℕ} (U : QMatrix n) : Prop :=
  (∀ P, IsPauli P → IsPauli (U * P * U.conjTranspose)) ∧
  (∀ P, IsPauli P → IsPauli (U.conjTranspose * P * U))

structure DiagonalUnaryFrame where
  entry : Bool → ℂ
  unit_modulus : ∀ b, ‖entry b‖ = 1

noncomputable def DiagonalUnaryFrame.tensorEntry (D : DiagonalUnaryFrame)
    {n : ℕ} (x : Bits n) : ℂ := ∏ i, D.entry (x i)

noncomputable def DiagonalUnaryFrame.conjugate (D : DiagonalUnaryFrame)
    {n : ℕ} (U : QMatrix n) : QMatrix n :=
  fun y x => star (D.tensorEntry y) * U y x * D.tensorEntry x

def Library.HasCommonDiagonalCliffordFrame (G : Library) : Prop :=
  ∃ D : DiagonalUnaryFrame, ∀ g, IsClifford (D.conjugate (G.matrix g))

def Library.IsEasy (G : Library) : Prop :=
  (∀ g, IsMonomial (G.matrix g)) ∨
  (∀ g, IsProductPreserving (G.matrix g)) ∨ G.HasCommonDiagonalCliffordFrame

def IsScalarUnitary {n : ℕ} (U : QMatrix n) : Prop :=
  ∃ c : ℝ, 0 < c ∧ U.conjTranspose * U = (c : ℂ) • (1 : QMatrix n)

def Library.HasUnaryFilter (G : Library) : Prop :=
  ∃ T : Gadget G 1 1, T.matrix.det ≠ 0 ∧ ¬ IsScalarUnitary T.matrix

/-- Relation correctness explicitly has no condition at zero. This is only the
numeric relation; machine encodings and polynomial output length remain separate. -/
def NormApprox (K : ℝ) (a : ℂ) (z : ℚ) : Prop :=
  0 ≤ z ∧ (a ≠ 0 → ‖a‖ / K ≤ (z : ℝ) ∧ (z : ℝ) ≤ K * ‖a‖)

theorem normApprox_zero {K : ℝ} {z : ℚ} : NormApprox K 0 z ↔ 0 ≤ z := by
  simp [NormApprox]

theorem normApprox_nonzero {K : ℝ} {a : ℂ} {z : ℚ} (ha : a ≠ 0) :
    NormApprox K a z ↔ 0 ≤ z ∧ ‖a‖ / K ≤ (z : ℝ) ∧ (z : ℝ) ≤ K * ‖a‖ := by
  simp [NormApprox, ha]

end AmplitudeNorm
