import AmplitudeNorm.FixedField
import AmplitudeNorm.RawProductPreserver

/-! Local product factors can be chosen in the original entry field, without
unitary normalization or adjoining square roots. -/
namespace AmplitudeNorm.ProductMachineField
open scoped BigOperators

/-- Every normalized two-coordinate slice is the corresponding normalized
local factor. The pivot is any nonzero matrix entry. -/
theorem slice_div_pivot {L : Type*} [Field L] {n : ℕ}
    (U : Matrix (Bits n) (Bits n) L) (p : Equiv.Perm (Fin n))
    (c : L) (B : Fin n → Matrix Bool Bool L)
    (hU : ∀ y x, U y x = c * ∏ i, B i (y (p i)) (x i))
    (y₀ x₀ : Bits n) (h₀ : U y₀ x₀ ≠ 0) (i : Fin n) (a b : Bool) :
    U (Function.update y₀ (p i) a) (Function.update x₀ i b) / U y₀ x₀ =
      B i a b / B i (y₀ (p i)) (x₀ i) := by
  classical
  let d := ∏ j ∈ Finset.univ.erase i, B j (y₀ (p j)) (x₀ j)
  have hp : U y₀ x₀ = c * (B i (y₀ (p i)) (x₀ i) * d) := by
    rw [hU, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hs : U (Function.update y₀ (p i) a) (Function.update x₀ i b) =
      c * (B i a b * d) := by
    rw [hU, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    have hpi : p j ≠ p i := fun h => hji (p.injective h)
    simp [Function.update_of_ne hji, Function.update_of_ne hpi]
  have hn : c * d ≠ 0 := by
    intro h
    apply h₀
    rw [hp]
    calc c * (B i (y₀ (p i)) (x₀ i) * d) = (c * d) * B i (y₀ (p i)) (x₀ i) := by ring
         _ = 0 := by rw [h, zero_mul]
  rw [hs, hp]
  calc
    _ = ((c * d) * B i a b) / ((c * d) * B i (y₀ (p i)) (x₀ i)) := by ring
    _ = _ := mul_div_mul_left _ _ hn

/-- Descent of a raw local product through any embedding of fields. The factors
are literal slices divided by a pivot, and thus stay in the entry field. -/
theorem exists_local_product_over_field {K L : Type*} [Field K] [Field L]
    (f : K →+* L) {n : ℕ} (U : Matrix (Bits n) (Bits n) K)
    (p : Equiv.Perm (Fin n)) (c : L) (B : Fin n → Matrix Bool Bool L)
    (hU : ∀ y x, f (U y x) = c * ∏ i, B i (y (p i)) (x i))
    (y₀ x₀ : Bits n) (h₀ : U y₀ x₀ ≠ 0) :
    ∃ (c₀ : K) (A : Fin n → Matrix Bool Bool K),
      c₀ ≠ 0 ∧ ∀ y x, U y x = c₀ * ∏ i, A i (y (p i)) (x i) := by
  classical
  let A : Fin n → Matrix Bool Bool K := fun i a b =>
    U (Function.update y₀ (p i) a) (Function.update x₀ i b) / U y₀ x₀
  refine ⟨U y₀ x₀, A, h₀, ?_⟩
  have hf₀ : f (U y₀ x₀) ≠ 0 := (map_ne_zero f).2 h₀
  have hb : (∏ i, B i (y₀ (p i)) (x₀ i)) ≠ 0 := by
    intro h
    apply hf₀
    rw [hU, h, mul_zero]
  have ha (i : Fin n) (a b : Bool) :
      f (A i a b) = B i a b / B i (y₀ (p i)) (x₀ i) := by
    simp only [A, map_div₀]
    exact slice_div_pivot (fun y x => f (U y x)) p c B hU y₀ x₀ hf₀ i a b
  intro y x
  apply f.injective
  simp only [map_mul, map_prod, ha, hU, Finset.prod_div_distrib]
  field_simp

/-- A complex raw product whose entries belong to an intermediate field has
local factors in that very same field. -/
theorem exists_local_product_in_intermediateField {n : ℕ}
    (F : IntermediateField ℚ ℂ) (U : QMatrix n)
    (hmem : ∀ y x, U y x ∈ F) (p : Equiv.Perm (Fin n))
    (c : ℂ) (B : Fin n → Matrix Bool Bool ℂ)
    (hU : ∀ y x, U y x = c * ∏ i, B i (y (p i)) (x i))
    (y₀ x₀ : Bits n) (h₀ : U y₀ x₀ ≠ 0) :
    ∃ (c₀ : F) (A : Fin n → Matrix Bool Bool F),
      c₀ ≠ 0 ∧ ∀ y x, U y x = (c₀ : ℂ) * ∏ i, (A i (y (p i)) (x i) : ℂ) := by
  let V : Matrix (Bits n) (Bits n) F := fun y x => ⟨U y x, hmem y x⟩
  have hv : V y₀ x₀ ≠ 0 := fun h => h₀ (congrArg Subtype.val h)
  obtain ⟨c₀, A, hc, he⟩ := exists_local_product_over_field F.subtype V p c B hU y₀ x₀ hv
  refine ⟨c₀, A, hc, ?_⟩
  intro y x
  have h := congrArg F.subtype (he y x)
  simp only [map_mul, map_prod] at h
  exact h

/-- Actual product preservation and unitarity suffice for a local product
representation over the original field containing the matrix entries. -/
theorem product_preserver_over_entry_field {n : ℕ}
    (F : IntermediateField ℚ ℂ) (U : QMatrix n)
    (hmem : ∀ y x, U y x ∈ F) (hpres : IsProductPreserving U)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1) :
    ∃ (p : Equiv.Perm (Fin n)) (c₀ : F) (A : Fin n → Matrix Bool Bool F),
      c₀ ≠ 0 ∧ ∀ y x, U y x = (c₀ : ℂ) * ∏ i, (A i (y (p i)) (x i) : ℂ) := by
  classical
  have hn : U ≠ 0 := by
    intro h
    rw [h, Matrix.conjTranspose_zero, zero_mul] at hl
    exact zero_ne_one hl
  have hex : ∃ y x, U y x ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (by ext y x; exact h y x)
  obtain ⟨y₀, x₀, h₀⟩ := hex
  obtain ⟨p, c, B, _, hU⟩ := RawProductPreserver.exists_raw_local_product U hpres hl hr
  obtain ⟨c₀, A, hc, he⟩ := exists_local_product_in_intermediateField F U hmem p c B hU y₀ x₀ h₀
  exact ⟨p, c₀, A, hc, he⟩

/-- In particular, each product-preserving library gate uses only constants
from the library's original fixed number field. -/
theorem library_gate_over_fixedField (G : Library) (g : Fin G.gateCount)
    (hpres : IsProductPreserving (G.matrix g)) :
    ∃ (p : Equiv.Perm (Fin (G.arity g))) (c₀ : G.fixedField)
      (A : Fin (G.arity g) → Matrix Bool Bool G.fixedField),
      c₀ ≠ 0 ∧ ∀ y x, G.matrix g y x =
        (c₀ : ℂ) * ∏ i, (A i (y (p i)) (x i) : ℂ) :=
  product_preserver_over_entry_field G.fixedField (G.matrix g)
    (G.matrix_mem_fixedField g) hpres (G.left_unitary g) (G.right_unitary g)

end AmplitudeNorm.ProductMachineField
