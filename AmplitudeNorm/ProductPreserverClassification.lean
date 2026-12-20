import AmplitudeNorm.RawProductPreserver
import AmplitudeNorm.NormalizeLocalProducts

/-!
Classification of physical product-preserving unitaries, with their global phase.
The input predicate is the original `PhysicalModel` predicate on all normalized
product vectors. No tensor-factorization or rank assumption is added.
-/
namespace AmplitudeNorm

/-- A unitary preserves product vectors exactly when it is a wire permutation
composed with unary unitaries and a global phase. The global phase makes this
statement valid also on zero wires. -/
theorem isProductPreserving_iff_localUnitaryPermutation {n : ℕ} (U : QMatrix n)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1) :
    IsProductPreserving U ↔ LocalProductMatrices.IsLocalUnitaryPermutation U := by
  constructor
  · intro h
    obtain ⟨p, c, A, _, he⟩ := RawProductPreserver.exists_raw_local_product U h hl hr
    exact NormalizeLocalProducts.normalize_local_product U p c A he hl
  · exact LocalProductMatrices.isProductPreserving_of_localUnitaryPermutation

end AmplitudeNorm
