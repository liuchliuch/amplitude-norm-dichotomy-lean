import AmplitudeNorm.CompactUnaryEntanglerMinor
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! Homogeneous determinant polynomials of actual tensor contractions. A
three-ray product grid detects every nonzero determinant without excluding the
computational point at infinity. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open MvPolynomial
variable {τ K : Type*} [Fintype τ] [DecidableEq τ] [Field K]

/-- A coefficient tensor contracted against independent homogeneous boundaries. -/
def boundaryPolynomial (v : (τ → Bool) → K) : MvPolynomial (τ × Bool) K :=
  ∑ x : τ → Bool, C (v x) * ∏ i, X (i, x i)

def boundaryContract (v : (τ → Bool) → K) (p : τ → K × K) : K :=
  ∑ x : τ → Bool, v x * ∏ i, if x i then (p i).2 else (p i).1

theorem eval_boundaryPolynomial (v : (τ → Bool) → K) (p : τ → K × K) :
    eval (fun x => if x.2 then (p x.1).2 else (p x.1).1) (boundaryPolynomial v) =
      boundaryContract v p := by
  simp only [boundaryPolynomial, boundaryContract, map_sum, map_mul, map_prod, eval_C, eval_X]

def pairWeight (i : τ) (p : τ × Bool) : ℕ := if p.1 = i then 1 else 0

theorem pairWeight_apply (i : τ) (a : (τ × Bool) →₀ ℕ) :
    Finsupp.weight (pairWeight i) a = a (i, false) + a (i, true) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_prod_type]
  simp only [pairWeight, smul_eq_mul, Fintype.sum_bool]
  simp [mul_ite, Finset.sum_add_distrib, add_comm]

theorem boundaryPolynomial_weighted (v : (τ → Bool) → K) (i : τ) :
    IsWeightedHomogeneous (pairWeight i) (boundaryPolynomial v) 1 := by
  apply IsWeightedHomogeneous.sum
  intro x hx
  apply IsWeightedHomogeneous.C_mul
  have h := IsWeightedHomogeneous.prod Finset.univ
    (fun j : τ => (X (j, x j) : MvPolynomial (τ × Bool) K))
    (fun j : τ => pairWeight i (j, x j))
    (fun j _ => isWeightedHomogeneous_X K (pairWeight i) (j, x j))
  simpa only [pairWeight, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

/-- Tensor slices indexed by the two retained output bits. -/
def boundaryDet (A : Bool → Bool → (τ → Bool) → K) : MvPolynomial (τ × Bool) K :=
  boundaryPolynomial (A false false) * boundaryPolynomial (A true true) -
    boundaryPolynomial (A false true) * boundaryPolynomial (A true false)

def contractDet (A : Bool → Bool → (τ → Bool) → K) (p : τ → K × K) : K :=
  boundaryContract (A false false) p * boundaryContract (A true true) p -
    boundaryContract (A false true) p * boundaryContract (A true false) p

theorem eval_boundaryDet (A : Bool → Bool → (τ → Bool) → K) (p : τ → K × K) :
    eval (fun x => if x.2 then (p x.1).2 else (p x.1).1) (boundaryDet A) = contractDet A p := by
  simp only [boundaryDet, contractDet, map_sub, map_mul, eval_boundaryPolynomial]

/-- Each independent boundary pair has homogeneous degree exactly two in
every supported determinant monomial, even when some slices vanish. -/
theorem boundaryDet_multihomogeneous (A : Bool → Bool → (τ → Bool) → K) :
    ∀ a ∈ (boundaryDet A).support, ∀ i, a (i, false) + a (i, true) = 2 := by
  intro a ha i
  have h : IsWeightedHomogeneous (pairWeight i) (boundaryDet A) 2 :=
    ((boundaryPolynomial_weighted (A false false) i).mul
      (boundaryPolynomial_weighted (A true true) i)).sub
    ((boundaryPolynomial_weighted (A false true) i).mul
      (boundaryPolynomial_weighted (A true false) i))
  simpa only [pairWeight_apply] using h (mem_support_iff.mp ha)

/-- Nonvanishing of an ordinary affine contraction already proves that the
homogeneous determinant polynomial is nonzero. -/
theorem boundaryDet_ne_zero_of_affine (A : Bool → Bool → (τ → Bool) → K)
    (t : τ → K) (ht : contractDet A (fun i => (1, t i)) ≠ 0) : boundaryDet A ≠ 0 := by
  intro h
  apply ht
  rw [← eval_boundaryDet, h, map_zero]

/-- Exact finite detection by any three actual nonzero projective boundary
rays at each port, including rays whose first coordinate is zero. -/
theorem exists_nonzero_boundary_grid (A : Bool → Bool → (τ → Bool) → K)
    (hA : boundaryDet A ≠ 0) (S : τ → Finset (K × K))
    (hnz : ∀ i v, v ∈ S i → ProjectiveGrid.NonzeroRay v)
    (hdist : ∀ i v, v ∈ S i → ∀ w, w ∈ S i → v ≠ w → ProjectiveGrid.DistinctRays v w)
    (hcard : ∀ i, 3 ≤ (S i).card) :
    ∃ p : τ → K × K, (∀ i, p i ∈ S i) ∧ contractDet A p ≠ 0 := by
  obtain ⟨p, hp, hne⟩ := ProjectiveGrid.exists_nonzero_on_ray_product_grid
    (fun _ : τ => 2) (boundaryDet A) hA (boundaryDet_multihomogeneous A) S hnz hdist hcard
  exact ⟨p, hp, by simpa only [eval_boundaryDet] using hne⟩

end AmplitudeNorm.CompactUnary
