import AmplitudeNorm.ProductPreserverBasics

/-! # Literal wire-permuted products of unary matrices -/
namespace AmplitudeNorm.LocalProductMatrices
open scoped BigOperators

/-- The global unit phase is explicit, including for a zero-wire gate. -/
def IsLocalUnitaryPermutation {n : ℕ} (U : QMatrix n) : Prop :=
  ∃ (p : Equiv.Perm (Fin n)) (c : ℂ) (A : Fin n → Matrix Bool Bool ℂ),
    ‖c‖ = 1 ∧ (∀ i, (A i).conjTranspose * A i = 1 ∧ A i * (A i).conjTranspose = 1) ∧
    ∀ y x, U y x = c * ∏ i, A i (y (p i)) (x i)

/-- Literal multiplication of a local-product matrix and a product vector. -/
theorem mulVec_local_product {n : ℕ} (U : QMatrix n)
    (p : Equiv.Perm (Fin n)) (c d : ℂ) (A : Fin n → Matrix Bool Bool ℂ)
    (f : Fin n → Bool → ℂ)
    (hU : ∀ y x, U y x = c * ∏ i, A i (y (p i)) (x i)) (y : Bits n) :
    U.mulVec (fun x => d * ∏ i, f i (x i)) y =
      (c * d) * ∏ i, ∑ b : Bool, A i (y (p i)) b * f i b := by
  classical
  simp only [Matrix.mulVec, dotProduct, hU]
  calc
    _ = (c * d) * ∑ x : Bits n, ∏ i, A i (y (p i)) (x i) * f i (x i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by rw [Fintype.prod_sum]

/-- Any wire-permuted local matrix product preserves all product vectors;
normalization and unitarity are unnecessary for this algebraic direction. -/
theorem local_product_preserves_product {n : ℕ} (U : QMatrix n)
    (p : Equiv.Perm (Fin n)) (c : ℂ) (A : Fin n → Matrix Bool Bool ℂ)
    (hU : ∀ y x, U y x = c * ∏ i, A i (y (p i)) (x i)) : IsProductPreserving U := by
  intro v hv _
  obtain ⟨d, f, hf⟩ := hv
  refine ⟨c * d, fun j b => ∑ a : Bool, A (p.symm j) b a * f (p.symm j) a, ?_⟩
  intro y
  have he : v = fun x => d * ∏ i, f i (x i) := funext hf
  rw [he, mulVec_local_product U p c d A f hU]
  congr 1
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.prod_comp p (fun j => ∑ a : Bool, A (p.symm j) (y j) a * f (p.symm j) a))

theorem isProductPreserving_of_localUnitaryPermutation {n : ℕ} {U : QMatrix n}
    (h : IsLocalUnitaryPermutation U) : IsProductPreserving U := by
  obtain ⟨p, c, A, _, _, he⟩ := h
  exact local_product_preserves_product U p c A he

end AmplitudeNorm.LocalProductMatrices
