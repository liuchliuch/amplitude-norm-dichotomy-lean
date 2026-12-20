import AmplitudeNorm.ProductMachineSemantics
import AmplitudeNorm.ProductPreserverClassification

namespace AmplitudeNorm.NoFilter

open CircuitUnitarity ProductMachineSemantics

/-- The complete circuit, before boundary pins, consists of independent
unary unitaries along a permutation of the wires, up to a global phase. -/
theorem circuit_paths {G : Library} {n : ℕ}
    (hG : ∀ g, IsProductPreserving (G.matrix g)) (C : Circuit G n) :
    LocalProductMatrices.IsLocalUnitaryPermutation C.eval := by
  apply (isProductPreserving_iff_localUnitaryPermutation C.eval
    (circuit_left_unitary C) (circuit_right_unitary C)).mp
  choose p c A h using fun g => (isProductPreserving_iff_localUnitaryPermutation
    (G.matrix g) (G.left_unitary g) (G.right_unitary g)).mp (hG g)
  let D : LocalData G := ⟨p, c, A, fun g => (h g).2.2⟩
  rintro v ⟨d, f, hv⟩ _
  have he : v = value (d, f) := funext hv
  rw [he, ← value_run D C]
  exact ⟨_, _, fun _ => rfl⟩

end AmplitudeNorm.NoFilter
