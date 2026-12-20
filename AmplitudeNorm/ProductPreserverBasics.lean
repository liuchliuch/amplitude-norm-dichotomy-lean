import AmplitudeNorm.PhysicalModel
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The physical normalized product-preservation predicate
The normalization premise is eliminated constructively at every width. All subsequent statements use the original PhysicalModel predicate.
-/
namespace AmplitudeNorm.ProductPreserverBasics
open scoped BigOperators

/-- Pure product tensors include arbitrary global scaling at every width. -/
theorem product_smul {n : ℕ} {v : Bits n → ℂ}
    (hv : IsProductVector v) (c : ℂ) : IsProductVector (c • v) := by
  obtain ⟨d, f, hf⟩ := hv
  exact ⟨c * d, f, fun x => by simp [hf x, mul_assoc]⟩

theorem product_zero {n : ℕ} : IsProductVector (0 : Bits n → ℂ) :=
  ⟨0, fun _ _ => 1, by simp⟩

/-- At positive width the explicit global scalar can be absorbed into one
unary factor, recovering the usual factor-only presentation exactly. -/
theorem product_iff_factor_only {n : ℕ} (hn : 0 < n) (v : Bits n → ℂ) :
    IsProductVector v ↔ ∃ f : Fin n → Bool → ℂ, ∀ x, v x = ∏ i, f i (x i) := by
  classical
  constructor
  · rintro ⟨c, f, hf⟩
    let j : Fin n := ⟨0, hn⟩
    refine ⟨fun i b => (if i = j then c else 1) * f i b, ?_⟩
    intro x
    rw [Finset.prod_mul_distrib]
    simp [hf, j]
  · rintro ⟨f, hf⟩
    exact ⟨1, f, by simpa using hf⟩

/-- At zero wires every amplitude is a scalar multiple of the empty tensor. -/
theorem zero_wire_product (v : Bits 0 → ℂ) : IsProductVector v := by
  refine ⟨v (fun i => Fin.elim0 i), fun i => Fin.elim0 i, ?_⟩
  intro x
  have hx : x = (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
  simp [hx]

/-- Every nonzero tensor admits a positive real scalar normalization. -/
theorem exists_normalizing_scalar {n : ℕ} (v : Bits n → ℂ) (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ IsNormalized (c • v) := by
  classical
  let N : ℝ := ∑ x, Complex.normSq (v x)
  have hN : 0 < N := by
    apply Finset.sum_pos'
    · intro x hx
      exact Complex.normSq_nonneg _
    · obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext h)
      exact ⟨x, Finset.mem_univ x, Complex.normSq_pos.mpr hx⟩
  have hs : Real.sqrt N ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN)
  have hsc : (Real.sqrt N : ℂ) ≠ 0 := by exact_mod_cast hs
  refine ⟨(Real.sqrt N : ℂ)⁻¹, inv_ne_zero hsc, ?_⟩
  unfold IsNormalized
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum]
  change Complex.normSq (Real.sqrt N : ℂ)⁻¹ * N = 1
  rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (le_of_lt hN)]
  exact inv_mul_cancel₀ (ne_of_gt hN)

/-- The literal normalized-product predicate implies preservation of every
product vector, including zero, at every width. -/
theorem preserves_all_product_vectors {n : ℕ} (U : QMatrix n)
    (hU : IsProductPreserving U) (v : Bits n → ℂ) (hv : IsProductVector v) :
    IsProductVector (U.mulVec v) := by
  classical
  by_cases hz : v = 0
  · subst v
    simpa using product_zero (n := n)
  · obtain ⟨c, hc, hnorm⟩ := exists_normalizing_scalar v hz
    have hprod := hU (c • v) (product_smul hv c) hnorm
    have hs := product_smul hprod c⁻¹
    simpa [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc] using hs

/-- Affine-chart product inputs are literal products and are never zero. -/
theorem affine_product_input {n : ℕ} (t : Fin n → ℂ) :
    IsProductVector (fun x : Bits n => ∏ i, if x i then t i else 1) ∧
      (fun x : Bits n => ∏ i, if x i then t i else 1) ≠ 0 := by
  constructor
  · exact ⟨1, fun i b => if b then t i else 1, fun _ => (one_mul _).symm⟩
  · intro h
    have he := congrFun h (fun _ => false)
    simp at he

/-- In particular actual product preservation holds for every affine-chart
product input, not just its explicitly normalized representative. -/
theorem preserves_affine_product_input {n : ℕ} (U : QMatrix n)
    (hU : IsProductPreserving U) (t : Fin n → ℂ) :
    IsProductVector (U.mulVec (fun x : Bits n => ∏ i, if x i then t i else 1)) :=
  preserves_all_product_vectors U hU _ (affine_product_input t).1

end AmplitudeNorm.ProductPreserverBasics
