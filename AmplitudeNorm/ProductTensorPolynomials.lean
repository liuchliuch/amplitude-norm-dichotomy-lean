import AmplitudeNorm.StateTensorPolynomial
import AmplitudeNorm.PhysicalModel
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Actual product coefficient tensors and their polynomial encoding -/
namespace AmplitudeNorm.ProductTensorPolynomials
open MvPolynomial StateTensorPolynomial MultiaffineFactors
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

theorem eval_tensorPolynomial (v : (ι → Bool) → K) (t : ι → K) :
    eval t (tensorPolynomial v) =
      ∑ x : ι → Bool, v x * ∏ i, if x i then t i else 1 := by
  classical
  simp only [tensorPolynomial, map_sum, eval_monomial]
  apply Finset.sum_congr rfl
  intro x hx
  congr 1
  rw [Finsupp.prod_fintype]
  · apply Finset.prod_congr rfl
    intro i hi
    simp only [booleanExponent_apply]
    cases x i <;> simp
  · intro i
    simp

/-- The polynomial of a literal product amplitude tensor is the product of
its literal unary affine polynomials, as a polynomial identity. -/
theorem tensorPolynomial_product [Infinite K] (f : ι → Bool → K) :
    tensorPolynomial (fun x => ∏ i, f i (x i)) =
      ∏ i, (C (f i false) + C (f i true) * X i) := by
  apply MvPolynomial.funext
  intro t
  rw [eval_tensorPolynomial]
  simp only [map_prod, map_add, map_mul, eval_C, eval_X]
  calc
    _ = ∑ x : ι → Bool, ∏ i, f i (x i) * (if x i then t i else 1) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.prod_mul_distrib]
    _ = ∏ i, ∑ b : Bool, f i b * (if b then t i else 1) := (Fintype.prod_sum (fun i (b : Bool) => f i b * (if b then t i else 1))).symm
    _ = _ := by simp [add_comm]

/-- Conversely this exact affine-product polynomial has the corresponding
product tensor as its coefficients. -/
theorem coeff_product_affine [Infinite K] (f : ι → Bool → K) (x : ι → Bool) :
    (∏ i, (C (f i false) + C (f i true) * X i)).coeff (booleanExponent x) =
      ∏ i, f i (x i) := by
  rw [← tensorPolynomial_product, coeff_tensorPolynomial]

theorem tensorPolynomial_smul [Infinite K] (c : K) (v : (ι → Bool) → K) :
    tensorPolynomial (c • v) = C c * tensorPolynomial v := by
  apply MvPolynomial.funext
  intro t
  simp only [eval_tensorPolynomial, map_mul, eval_C, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- The original physical product-vector predicate is exactly the encoded
scalar-times-product-of-unaries polynomial condition, including zero wires. -/
theorem physical_product_iff_polynomial {n : ℕ} (v : AmplitudeNorm.Bits n → ℂ) :
    AmplitudeNorm.IsProductVector v ↔
      ∃ c : ℂ, ∃ f : Fin n → Bool → ℂ,
        tensorPolynomial v = C c * ∏ i, (C (f i false) + C (f i true) * X i) := by
  constructor
  · rintro ⟨c, f, hf⟩
    have he : v = c • (fun x => ∏ i, f i (x i)) := funext hf
    exact ⟨c, f, by rw [he, tensorPolynomial_smul, tensorPolynomial_product]⟩
  · rintro ⟨c, f, hf⟩
    refine ⟨c, f, ?_⟩
    intro x
    have h := congrArg (fun P => P.coeff (booleanExponent x)) hf
    simpa only [coeff_tensorPolynomial, coeff_C_mul, coeff_product_affine] using h

end AmplitudeNorm.ProductTensorPolynomials
