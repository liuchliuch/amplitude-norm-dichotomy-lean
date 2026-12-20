import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Finset.Option
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! # Polynomial nonvanishing on grids
The affine product-grid theorem is stated for actual multivariate polynomials.
The one-pair projective theorem uses the standard chart: `some t` represents
`[1:t]`, and `none` represents `[0:1]`. For a degree-d homogenization of p,
evaluation at infinity is p.coeff d, not its ordinary affine evaluation.
The transport from arbitrary multihomogeneous two-coordinate-pair polynomials
to a product of projective charts is not asserted here.
-/
namespace AmplitudeNorm.PolynomialGrid

variable {K σ : Type*} [Field K] [Finite σ]

/-- Degrees and grid sizes may differ between coordinates. -/
theorem eq_zero_of_affine_grid (P : MvPolynomial σ K) (S : σ → Finset K)
    (d : σ → ℕ) (hdeg : ∀ i, P.degreeOf i ≤ d i)
    (hcard : ∀ i, d i + 1 ≤ (S i).card)
    (heval : ∀ x : σ → K, (∀ i, x i ∈ S i) → MvPolynomial.eval x P = 0) :
    P = 0 :=
  MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P S
    (fun i => lt_of_le_of_lt (hdeg i) (by have := hcard i; omega)) heval

/-- A nonzero polynomial has a nonzero evaluation somewhere on the finite grid. -/
theorem exists_nonzero_on_affine_grid (P : MvPolynomial σ K) (hP : P ≠ 0)
    (S : σ → Finset K) (d : σ → ℕ) (hdeg : ∀ i, P.degreeOf i ≤ d i)
    (hcard : ∀ i, d i + 1 ≤ (S i).card) :
    ∃ x : σ → K, (∀ i, x i ∈ S i) ∧ MvPolynomial.eval x P ≠ 0 := by
  by_contra h
  push Not at h
  exact hP (eq_zero_of_affine_grid P S d hdeg hcard h)

/-- Infinite affine coordinate sets determine every polynomial, with no fixed
uniform degree bound required. -/
theorem eq_zero_of_infinite_affine_grid (P : MvPolynomial σ K) (S : σ → Set K)
    (hS : ∀ i, (S i).Infinite)
    (heval : ∀ x : σ → K, (∀ i, x i ∈ S i) → MvPolynomial.eval x P = 0) :
    P = 0 := by
  classical
  choose T hsub hfin hcard using
    fun i => (hS i).exists_subset_ncard_eq (P.degreeOf i + 1)
  apply eq_zero_of_affine_grid P (fun i => (hfin i).toFinset) P.degreeOf
    (fun _ => le_rfl)
  · intro i
    rw [← Set.ncard_eq_toFinset_card (T i) (hfin i), hcard i]
  · intro x hx
    apply heval x
    intro i
    exact hsub i ((hfin i).mem_toFinset.mp (hx i))

/-- The nonvanishing version for infinite affine product grids. -/
theorem exists_nonzero_on_infinite_affine_grid (P : MvPolynomial σ K) (hP : P ≠ 0)
    (S : σ → Set K) (hS : ∀ i, (S i).Infinite) :
    ∃ x : σ → K, (∀ i, x i ∈ S i) ∧ MvPolynomial.eval x P ≠ 0 := by
  by_contra h
  push Not at h
  exact hP (eq_zero_of_infinite_affine_grid P S hS h)

/-- The chart evaluation of the homogeneous degree-d binary form attached to p.
This definition is used only with the explicit hypothesis p.natDegree ≤ d. -/
def projectiveChartEval (d : ℕ) (p : Polynomial K) : Option K → K
  | none => p.coeff d
  | some t => p.eval t

/-- A binary form of degree at most d has at most d distinct projective zeros,
including the possible zero at infinity. Here the form is represented by its
polynomial in the chart [1:t], with prescribed homogeneous degree d. -/
theorem eq_zero_of_projective_chart_grid (p : Polynomial K) (d : ℕ)
    (hdeg : p.natDegree ≤ d) (S : Finset (Option K))
    (hcard : d + 1 ≤ S.card)
    (heval : ∀ r ∈ S, projectiveChartEval d p r = 0) : p = 0 := by
  classical
  by_contra hp
  have he : ∀ t ∈ S.eraseNone, p.eval t = 0 := by
    intro t ht
    exact heval (some t) (Finset.mem_eraseNone.mp ht)
  apply hp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p S.eraseNone he
  by_cases hinf : none ∈ S
  · have hc : p.coeff d = 0 := heval none hinf
    have hlt : p.natDegree < d := by
      have hne : p.natDegree ≠ d := by
        intro h
        apply Polynomial.leadingCoeff_ne_zero.mpr hp
        simpa [Polynomial.leadingCoeff, h] using hc
      omega
    rw [Finset.card_eraseNone_of_mem hinf]
    omega
  · rw [Finset.card_eraseNone_of_not_mem hinf]
    omega

/-- A nonzero binary form has a nonzero evaluation on any sufficiently large
set of projective chart points, allowing the point at infinity. -/
theorem exists_nonzero_on_projective_chart_grid (p : Polynomial K) (hp : p ≠ 0)
    (d : ℕ) (hdeg : p.natDegree ≤ d) (S : Finset (Option K))
    (hcard : d + 1 ≤ S.card) :
    ∃ r ∈ S, projectiveChartEval d p r ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (eq_zero_of_projective_chart_grid p d hdeg S hcard h)

end AmplitudeNorm.PolynomialGrid
