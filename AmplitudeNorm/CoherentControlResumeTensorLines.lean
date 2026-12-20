import AmplitudeNorm.CoherentControlPolynomialLines
import AmplitudeNorm.ProductTensorPolynomials

/-! Finite-line rigidity for the actual coefficient tensors of product-boundary
families. This recovers every ancillary matrix-unit coefficient from the
infinite grid, rather than assuming that arbitrary ancillary matrices are
physically available. -/
noncomputable section
namespace AmplitudeNorm.CoherentControl
open MvPolynomial StateTensorPolynomial MultiaffineFactors
variable {σ E ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype E] [Fintype ι]

/-- Independent affine boundary factors for a Boolean coefficient tensor. -/
def affineTensor (x : σ → ℂ) (b : σ → Bool) : ℂ :=
  ∏ i, if b i then x i else 1

/-- A finite union of nonzero lines on an infinite product boundary grid
forces every literal coefficient of the family into one common line. -/
theorem tensor_coefficients_in_one_line
    (T : (σ → Bool) → E → ℂ) (L : ι → E → ℂ)
    (hL : ∀ j, ∃ e, L j e ≠ 0) (S : σ → Set ℂ) (hS : ∀ i, (S i).Infinite)
    (hcover : ∀ x : σ → ℂ, (∀ i, x i ∈ S i) →
      ∃ j : ι, ∃ c : ℂ, ∀ e, (∑ b, T b e * affineTensor x b) = c * L j e) :
    ∃ j : ι, ∃ c : (σ → Bool) → ℂ, ∀ b e, T b e = c b * L j e := by
  let P : E → MvPolynomial σ ℂ := fun e => tensorPolynomial (fun b => T b e)
  obtain ⟨j, q, hq⟩ := fixed_line_polynomial_of_infinite_grid P L hL S hS
    (by intro x hx; simpa only [P, ProductTensorPolynomials.eval_tensorPolynomial,
      affineTensor] using hcover x hx)
  refine ⟨j, fun b => q.coeff (booleanExponent b), ?_⟩
  intro b e
  have he := congrArg (fun R : MvPolynomial σ ℂ => R.coeff (booleanExponent b)) (hq e)
  simp only [P, coeff_tensorPolynomial, coeff_C_mul] at he
  exact he.trans (mul_comm _ _)

/-- Consequently the full linear extension, not just physical product
boundaries, has image in the one line. This is an algebraic identity only. -/
theorem tensor_linear_extension_in_one_line
    (T : (σ → Bool) → E → ℂ) (L : ι → E → ℂ)
    (hL : ∀ j, ∃ e, L j e ≠ 0) (S : σ → Set ℂ) (hS : ∀ i, (S i).Infinite)
    (hcover : ∀ x : σ → ℂ, (∀ i, x i ∈ S i) →
      ∃ j : ι, ∃ c : ℂ, ∀ e, (∑ b, T b e * affineTensor x b) = c * L j e) :
    ∃ j : ι, ∀ B : (σ → Bool) → ℂ, ∃ c : ℂ,
      ∀ e, (∑ b, B b * T b e) = c * L j e := by
  obtain ⟨j, c, hc⟩ := tensor_coefficients_in_one_line T L hL S hS hcover
  refine ⟨j, fun B => ⟨∑ b, B b * c b, ?_⟩⟩
  intro e
  simp only [hc, Finset.sum_mul, mul_assoc]

end AmplitudeNorm.CoherentControl
