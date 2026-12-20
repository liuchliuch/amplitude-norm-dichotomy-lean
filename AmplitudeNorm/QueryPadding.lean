import AmplitudeNorm.CircuitUnitarity
import AmplitudeNorm.RelationalOracle

/-!
# A nonzero one-gate query

A library outside the three easy classes has at least one gate. Its placement
on its own ordered ports gives a one-gate circuit. Unitarity guarantees that
some output has nonzero amplitude on the all-zero input.
-/

namespace AmplitudeNorm.Amplification

/-- A fixed nonzero amplitude for padding a query to positive gate count. -/
theorem exists_pad (G : Library) (hG : ¬ G.IsEasy) :
    ∃ pad : RelationalOracle.Instance G, pad.circuit.length = 1 ∧ pad.amplitude ≠ 0 := by
  have hn : ¬ ∀ g, IsMonomial (G.matrix g) := fun h => hG (Or.inl h)
  obtain ⟨g, _⟩ := not_forall.mp hn
  let C : Circuit G (G.arity g) := [⟨g, Function.Embedding.refl _⟩]
  let x : Bits (G.arity g) := fun _ => false
  have hex : ∃ y, C.eval y x ≠ 0 := by
    by_contra! hz
    have hcol := congrArg (fun M : QMatrix (G.arity g) => M x x)
      (CircuitUnitarity.circuit_left_unitary C)
    simp [Matrix.mul_apply, hz] at hcol
  obtain ⟨y, hy⟩ := hex
  exact ⟨⟨G.arity g, C, x, y⟩, rfl, hy⟩

end AmplitudeNorm.Amplification
