import AmplitudeNorm.PolynomialGrid
import Mathlib.Algebra.MvPolynomial.CommRing

/-! An algebraic family whose values lie in finitely many lines on an infinite
independent product grid lies identically in one fixed line. This is polynomial
identity propagation, never a physical sum or basis-change operation. -/
namespace AmplitudeNorm.CoherentControl
open MvPolynomial
variable {K σ E ι : Type*} [Field K] [Finite σ] [Fintype E] [Fintype ι]

/-- On an infinite product grid a polynomial family cannot switch between a
finite collection of vector lines. The conclusion gives all coefficient wedges. -/
theorem fixed_line_wedges_of_infinite_grid
    (P : E → MvPolynomial σ K) (L : ι → E → K) (S : σ → Set K)
    (hS : ∀ i, (S i).Infinite)
    (hcover : ∀ x : σ → K, (∀ i, x i ∈ S i) →
      ∃ j : ι, ∃ c : K, ∀ e, eval x (P e) = c * L j e) :
    ∃ j : ι, ∀ e f, P e * C (L j f) - P f * C (L j e) = 0 := by
  classical
  by_contra hn
  push Not at hn
  choose e f hnonzero using hn
  let W : ι → MvPolynomial σ K := fun j => P (e j) * C (L j (f j)) - P (f j) * C (L j (e j))
  have hprod : (∏ j, W j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hnonzero j)
  apply hprod
  apply PolynomialGrid.eq_zero_of_infinite_affine_grid _ S hS
  intro x hx
  obtain ⟨j, c, hc⟩ := hcover x hx
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp only [W, map_sub, map_mul, eval_C]
  rw [hc (e j), hc (f j)]
  ring

/-- Choosing one nonzero coordinate of the fixed line gives one scalar
polynomial multiplying that line, with no pointwise choice remaining. -/
theorem fixed_line_polynomial_of_infinite_grid
    (P : E → MvPolynomial σ K) (L : ι → E → K)
    (hL : ∀ j, ∃ e, L j e ≠ 0) (S : σ → Set K) (hS : ∀ i, (S i).Infinite)
    (hcover : ∀ x : σ → K, (∀ i, x i ∈ S i) →
      ∃ j : ι, ∃ c : K, ∀ e, eval x (P e) = c * L j e) :
    ∃ j : ι, ∃ q : MvPolynomial σ K, ∀ e, P e = C (L j e) * q := by
  obtain ⟨j, hj⟩ := fixed_line_wedges_of_infinite_grid P L S hS hcover
  obtain ⟨k, hk⟩ := hL j
  refine ⟨j, C ((L j k)⁻¹) * P k, ?_⟩
  intro e
  have hw := sub_eq_zero.mp (hj e k)
  have hC : C (L j k) ≠ (0 : MvPolynomial σ K) := by simpa using hk
  apply mul_right_cancel₀ hC
  calc
    P e * C (L j k) = P k * C (L j e) := hw
    _ = C (L j e) * (C ((L j k)⁻¹) * P k) * C (L j k) := by
      rw [show C (L j e) * (C ((L j k)⁻¹) * P k) * C (L j k) =
        P k * C (L j e) * (C ((L j k)⁻¹) * C (L j k)) by ring,
        ← map_mul, inv_mul_cancel₀ hk, map_one, mul_one]

/-- In particular the same one fixed line contains every complex ancillary
assignment, not only the physically witnessed infinite product grid. -/
theorem fixed_line_all_evaluations
    (P : E → MvPolynomial σ K) (L : ι → E → K)
    (hL : ∀ j, ∃ e, L j e ≠ 0) (S : σ → Set K) (hS : ∀ i, (S i).Infinite)
    (hcover : ∀ x : σ → K, (∀ i, x i ∈ S i) →
      ∃ j : ι, ∃ c : K, ∀ e, eval x (P e) = c * L j e) :
    ∃ j : ι, ∀ x : σ → K, ∃ c : K, ∀ e, eval x (P e) = c * L j e := by
  obtain ⟨j, q, hq⟩ := fixed_line_polynomial_of_infinite_grid P L hL S hS hcover
  refine ⟨j, fun x => ⟨eval x q, fun e => ?_⟩⟩
  rw [hq, map_mul, eval_C]
  exact mul_comm _ _

end AmplitudeNorm.CoherentControl
