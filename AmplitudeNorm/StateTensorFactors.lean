import AmplitudeNorm.StateTensorPolynomial
import AmplitudeNorm.PolynomialTensorFactors

/-! # Actual tensor factors from polynomial divisors
The factors here are arrays of amplitudes on complementary sets of the original
ports. In particular the second factor retains ports absent from the polynomial.
-/
namespace AmplitudeNorm.StateTensorFactors
open MvPolynomial MultiaffineFactors StateTensorPolynomial PolynomialTensorFactors
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- A literal nonzero coefficient-array factorization across all original ports. -/
def FactorsAcross (v : (ι → Bool) → K) (S : Finset ι) : Prop :=
  ∃ (vp : ({i : ι // i ∈ S} → Bool) → K)
    (vq : ({i : ι // i ∉ S} → Bool) → K),
    vp ≠ 0 ∧ vq ≠ 0 ∧ ∀ x, v x =
      vp (fun i => x i.val) * vq (fun i => x i.val)

/-- A nonzero actual tensor stays nonzero under its polynomial encoding. -/
theorem tensorPolynomial_ne_zero {v : (ι → Bool) → K} (hv : v ≠ 0) :
    tensorPolynomial v ≠ 0 := by
  intro h
  apply hv
  funext x
  have hc := congrArg (fun P : MvPolynomial ι K => P.coeff (booleanExponent x)) h
  simpa using hc

/-- Polynomial multiplication induces an actual tensor bipartition. Both
amplitude arrays are nonzero, and the complement contains every absent port. -/
theorem factorsAcross_of_polynomial_mul (v : (ι → Bool) → K) (hv : v ≠ 0)
    (P Q : MvPolynomial ι K) (h : tensorPolynomial v = P * Q) :
    FactorsAcross v P.vars := by
  have hn : P * Q ≠ 0 := h ▸ tensorPolynomial_ne_zero hv
  have ha : IsMultiaffine (P * Q) := h ▸ tensorPolynomial_multiaffine v
  obtain ⟨p, q, _, _, hc⟩ := multiaffine_product_tensor_factors P Q hn ha
  let vp := fun x => p.coeff (booleanExponent x)
  let vq := fun x => q.coeff (booleanExponent x)
  have he : ∀ x, v x = vp (fun i => x i.val) * vq (fun i => x i.val) := by
    intro x
    rw [← coeff_tensorPolynomial v x, h]
    exact hc x
  refine ⟨vp, vq, ?_, ?_, he⟩
  · intro hz
    apply hv
    funext x
    simpa [hz] using he x
  · intro hz
    apply hv
    funext x
    simpa [hz] using he x

/-- Any polynomial divisor gives a genuine factor of the actual state tensor. -/
theorem factorsAcross_of_dvd (v : (ι → Bool) → K) (hv : v ≠ 0)
    (P : MvPolynomial ι K) (hd : P ∣ tensorPolynomial v) :
    FactorsAcross v P.vars := by
  obtain ⟨Q, hQ⟩ := hd
  exact factorsAcross_of_polynomial_mul v hv P Q hQ

/-- Every member of an actual finite product presentation splits off from the
state tensor, with no assumption that polynomial and tensor factors correspond. -/
theorem factorsAcross_of_scalar_prod {J : Type*} [Fintype J]
    (v : (ι → Bool) → K) (hv : v ≠ 0) (u : K) (f : J → MvPolynomial ι K)
    (h : tensorPolynomial v = C u * ∏ j, f j) (j : J) :
    FactorsAcross v (f j).vars := by
  classical
  apply factorsAcross_of_dvd v hv (f j)
  rw [h]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f (Finset.mem_univ j)) _

/-- Nonzero tensors admit a polynomial irreducible factorization whose factors
are proved to split their actual amplitude array. Variable supports are disjoint;
all other ports, including absent ones, remain in each complementary factor. -/
theorem exists_disjoint_irreducible_tensor_factors
    (v : (ι → Bool) → K) (hv : v ≠ 0) :
    ∃ (n : ℕ) (u : K) (f : Fin n → MvPolynomial ι K),
      u ≠ 0 ∧ tensorPolynomial v = C u * ∏ j, f j ∧
      (∀ j, Irreducible (f j)) ∧ (∀ j, IsMultiaffine (f j)) ∧
      Pairwise (fun j k => Disjoint (f j).vars (f k).vars) ∧
      ∀ j, FactorsAcross v (f j).vars := by
  obtain ⟨n, u, f, hu, he, hi, ha, hd⟩ :=
    exists_disjoint_irreducible_factorization (tensorPolynomial v)
      (tensorPolynomial_ne_zero hv) (tensorPolynomial_multiaffine v)
  exact ⟨n, u, f, hu, he, hi, ha, hd, factorsAcross_of_scalar_prod v hv u f he⟩

/-- An absent polynomial variable is an explicit computational-zero unary in
the original amplitude array, not a port that may be discarded. -/
theorem absent_port_computational_zero (v : (ι → Bool) → K) (i : ι)
    (hi : i ∉ (tensorPolynomial v).vars) (x : ι → Bool) :
    v x = (if x i then (0 : K) else 1) * v (Function.update x i false) := by
  simpa only [coeff_tensorPolynomial] using
    absent_variable_computational_zero_factor (tensorPolynomial v) i hi x

end AmplitudeNorm.StateTensorFactors
