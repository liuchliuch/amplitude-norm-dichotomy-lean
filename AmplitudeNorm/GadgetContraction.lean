import AmplitudeNorm.BoundaryContraction
import AmplitudeNorm.CircuitUnitarity

/-!
# Every actual physical gadget is a contraction

This theorem discharges the unitary premise in the boundary-map lemma using
the actual library and ordered-placement circuit semantics. No operator-norm
or extraction-contraction hypothesis is assumed.
-/
namespace AmplitudeNorm

/-- Every physical postselected map is contractive on its whole input space. -/
theorem Gadget.norm_le {G : Library} {m n : ℕ} (T : Gadget G m n)
    (v : EuclideanSpace ℂ (Bits m)) : ‖Matrix.toEuclideanLin T.matrix v‖ ≤ ‖v‖ :=
  T.norm_le_of_circuit_unitary
    (CircuitUnitarity.circuit_left_unitary T.circuit)
    (CircuitUnitarity.circuit_right_unitary T.circuit) v

end AmplitudeNorm
