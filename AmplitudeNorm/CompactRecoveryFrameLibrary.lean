import AmplitudeNorm.CompactRecoveryPauliEasy
import AmplitudeNorm.CliffordFrameAlgebraic
import AmplitudeNorm.ProductMachineSemantics

/-! A semantic algebraic diagonal-coordinate library. This relabels the
matrices of the same finite gate syntax; it does not add a physical frame
gate. Every coordinate gadget is related to an original gadget below. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CircuitUnitarity CliffordAlgebraic CliffordFrameAlgebraic ProductMachineSemantics

structure AlgebraicDiagonalFrame where
  frame : DiagonalUnaryFrame
  algebraic : ∀ b, IsAlgebraic ℚ (frame.entry b)

theorem AlgebraicDiagonalFrame.tensor_algebraic (D : AlgebraicDiagonalFrame)
    {n : ℕ} (x : Bits n) : IsAlgebraic ℚ (D.frame.tensorEntry x) :=
  algebraic_prod _ _ (fun _ _ => D.algebraic _)

def frameLibrary (G : Library) (D : AlgebraicDiagonalFrame) : Library where
  gateCount := G.gateCount
  arity := G.arity
  matrix g := D.frame.conjugate (G.matrix g)
  algebraic g y x := by
    exact (((D.tensor_algebraic y).algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom).mul
      (G.algebraic g y x)).mul (D.tensor_algebraic x)
  left_unitary g := conjugate_left_unitary D.frame _ (G.left_unitary g)
  right_unitary g := by
    rw [← conjugate_star, ← D.frame.conjugate_mul, G.right_unitary, D.frame.conjugate_one]

def unframePlaced {G : Library} {D : AlgebraicDiagonalFrame} {n : ℕ}
    (p : PlacedGate (frameLibrary G D) n) : PlacedGate G n := ⟨p.gate,p.wires⟩

def unframeCircuit {G : Library} {D : AlgebraicDiagonalFrame} {n : ℕ}
    (C : Circuit (frameLibrary G D) n) : Circuit G n := C.map unframePlaced

theorem unframePlaced_matrix {G : Library} {D : AlgebraicDiagonalFrame} {n : ℕ}
    (p : PlacedGate (frameLibrary G D) n) : p.matrix = D.frame.conjugate (unframePlaced p).matrix := by
  rw [placed_eq_lift, placed_eq_lift, D.frame.conjugate_lift]
  rfl

theorem unframeCircuit_eval {G : Library} {D : AlgebraicDiagonalFrame} {n : ℕ}
    (C : Circuit (frameLibrary G D) n) : C.eval = D.frame.conjugate (unframeCircuit C).eval := by
  induction C with
  | nil => exact (D.frame.conjugate_one n).symm
  | cons p ps ih =>
    rw [Circuit.eval_cons, ih, unframePlaced_matrix, ← D.frame.conjugate_mul]
    rfl

def unframeGadget {G : Library} {D : AlgebraicDiagonalFrame} {m n : ℕ}
    (S : Gadget (frameLibrary G D) m n) : Gadget G m n where
  width := S.width
  circuit := unframeCircuit S.circuit
  inputPorts := S.inputPorts
  outputPorts := S.outputPorts
  initialBits := S.initialBits
  finalBits := S.finalBits

theorem frame_tensorEntry_fill (D : DiagonalUnaryFrame) {m n : ℕ} (p : Fin m ↪ Fin n)
    (fixed : Bits n) (x : Bits m) :
    D.tensorEntry (fillPorts p fixed x) =
      outsideProduct p (fun _ b => D.entry b) fixed * D.tensorEntry x := by
  rw [DiagonalUnaryFrame.tensorEntry, product_split p]
  simp only [fillPorts_on_port]
  congr 1
  unfold outsideProduct
  apply Finset.prod_congr rfl
  intro i hi
  rw [fillPorts_off_port]
  simpa using hi

def privateFramePhase {G : Library} (D : DiagonalUnaryFrame) {m n : ℕ} (S : Gadget G m n) : ℂ :=
  star (outsideProduct S.outputPorts (fun _ b => D.entry b) S.finalBits) *
    outsideProduct S.inputPorts (fun _ b => D.entry b) S.initialBits

theorem privateFramePhase_ne_zero {G : Library} (D : DiagonalUnaryFrame) {m n : ℕ}
    (S : Gadget G m n) : privateFramePhase D S ≠ 0 := by
  have hn (b : Bool) : D.entry b ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [D.unit_modulus]
    norm_num
  apply mul_ne_zero
  · apply star_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hn _)
  · exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hn _)

/-- All unrestricted private ancillas contribute one fixed nonzero phase.
The open endpoints have exactly the expected diagonal-coordinate factors. -/
theorem unframeGadget_matrix {G : Library} {D : AlgebraicDiagonalFrame} {m n : ℕ}
    (S : Gadget (frameLibrary G D) m n) (y : Bits n) (x : Bits m) :
    S.matrix y x = privateFramePhase D.frame S *
      (star (D.frame.tensorEntry y) * (unframeGadget S).matrix y x * D.frame.tensorEntry x) := by
  change S.circuit.eval (fillPorts S.outputPorts S.finalBits y) (fillPorts S.inputPorts S.initialBits x) = _
  rw [unframeCircuit_eval]
  simp only [DiagonalUnaryFrame.conjugate, frame_tensorEntry_fill, star_mul]
  change _ = privateFramePhase D.frame S *
    (star (D.frame.tensorEntry y) *
      (unframeCircuit S.circuit).eval (fillPorts S.outputPorts S.finalBits y)
        (fillPorts S.inputPorts S.initialBits x) * D.frame.tensorEntry x)
  unfold privateFramePhase
  ring

end AmplitudeNorm.CompactRecovery
