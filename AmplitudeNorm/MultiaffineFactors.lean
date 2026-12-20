import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Actual disjoint-variable factorization of multiaffine polynomials
A dehomogenized polynomial does not record an absent port as an irreducible
factor: absence of a variable means all coefficients using that variable are
zero. Such a port is a fixed computational unary in the tensor interpretation.
The theorems below establish polynomial factorization, not the full homogeneous
port-factor classification or unitary balance.
-/
namespace AmplitudeNorm.MultiaffineFactors

open MvPolynomial
variable {K ι : Type*} [Field K]

/-- Each variable occurs with degree at most one. -/
def IsMultiaffine (P : MvPolynomial ι K) : Prop := ∀ i, P.degreeOf i ≤ 1

/-- Every divisor of a nonzero multiaffine polynomial is multiaffine. -/
theorem multiaffine_of_dvd {P Q : MvPolynomial ι K} (hP : P ≠ 0)
    (ha : IsMultiaffine P) (hdiv : Q ∣ P) : IsMultiaffine Q := by
  obtain ⟨R, rfl⟩ := hdiv
  have hQ : Q ≠ 0 := left_ne_zero_of_mul hP
  have hR : R ≠ 0 := right_ne_zero_of_mul hP
  intro i
  have h := ha i
  rw [degreeOf_mul_eq hQ hR] at h
  omega

/-- Complementary factors cannot use the same variable. -/
theorem disjoint_vars_of_mul_multiaffine [DecidableEq ι]
    {P Q : MvPolynomial ι K} (hn : P * Q ≠ 0) (ha : IsMultiaffine (P * Q)) :
    Disjoint P.vars Q.vars := by
  apply Finset.disjoint_left.mpr
  intro i hp hq
  have hp' := mem_vars_iff_degreeOf_ne_zero.mp hp
  have hq' := mem_vars_iff_degreeOf_ne_zero.mp hq
  have h := ha i
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at h
  omega

/-- A scalar multiple of an indexed product has the sum of the factor degrees. -/
theorem degreeOf_scalar_prod {J : Type*} [Fintype J]
    (u : K) (hu : u ≠ 0) (f : J → MvPolynomial ι K) (hf : ∀ j, f j ≠ 0) (i : ι) :
    (C u * ∏ j, f j).degreeOf i = ∑ j, (f j).degreeOf i := by
  classical
  rw [degreeOf_mul_eq (by simpa using hu) (Finset.prod_ne_zero_iff.mpr (by simpa using hf)),
    degreeOf_C, zero_add, degreeOf_prod_eq Finset.univ f (by simpa using hf)]

/-- All factors in any nonzero scalar-times-product presentation inherit the
multiaffine bound, without needing irreducibility. -/
theorem factors_multiaffine {J : Type*} [Fintype J]
    (u : K) (hu : u ≠ 0) (f : J → MvPolynomial ι K) (hf : ∀ j, f j ≠ 0)
    (ha : IsMultiaffine (C u * ∏ j, f j)) : ∀ j, IsMultiaffine (f j) := by
  classical
  intro j i
  have hsum := ha i
  rw [degreeOf_scalar_prod u hu f hf] at hsum
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum

/-- Distinct indexed factors have disjoint variable sets, even if a presented
factorization attempted to repeat a nonconstant factor. -/
theorem factors_pairwise_disjoint {J : Type*} [Fintype J] [DecidableEq ι]
    (u : K) (hu : u ≠ 0) (f : J → MvPolynomial ι K) (hf : ∀ j, f j ≠ 0)
    (ha : IsMultiaffine (C u * ∏ j, f j)) :
    Pairwise (fun j k => Disjoint (f j).vars (f k).vars) := by
  classical
  intro j k hjk
  apply Finset.disjoint_left.mpr
  intro i hj hk
  have hj' := mem_vars_iff_degreeOf_ne_zero.mp hj
  have hk' := mem_vars_iff_degreeOf_ne_zero.mp hk
  have hsum := ha i
  rw [degreeOf_scalar_prod u hu f hf] at hsum
  have hle : (f j).degreeOf i + (f k).degreeOf i ≤ ∑ l, (f l).degreeOf i := by
    calc
      _ = ∑ l ∈ ({j, k} : Finset J), (f l).degreeOf i := by simp [hjk]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
  omega

/-- The variable sets of nonzero factors cover exactly the variables of the
product; scalar units contribute no variables. -/
theorem mem_vars_scalar_prod_iff {J : Type*} [Fintype J]
    (u : K) (hu : u ≠ 0) (f : J → MvPolynomial ι K) (hf : ∀ j, f j ≠ 0) (i : ι) :
    i ∈ (C u * ∏ j, f j).vars ↔ ∃ j, i ∈ (f j).vars := by
  classical
  simp only [mem_vars_iff_degreeOf_ne_zero, degreeOf_scalar_prod u hu f hf]
  constructor
  · intro h
    by_contra he
    push Not at he
    apply h
    exact Finset.sum_eq_zero (fun j _ => he j)
  · rintro ⟨j, hj⟩ he
    have hle := Finset.single_le_sum (f := fun j => (f j).degreeOf i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [he] at hle
    exact hj (Nat.eq_zero_of_le_zero hle)

/-- Irreducible factors over a field really use some variable. -/
theorem irreducible_vars_nonempty (P : MvPolynomial ι K) (hP : Irreducible P) :
    P.vars.Nonempty := by
  classical
  by_contra h
  have he : P = C (P.coeff 0) := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp h)
  have hc : P.coeff 0 ≠ 0 := by
    intro hc
    exact hP.ne_zero (by simpa [hc] using he)
  exact hP.not_isUnit (he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map C)

/-- Each variable present in a multiaffine product belongs to exactly one
factor. This asserts ownership only of present variables. -/
theorem existsUnique_factor_of_mem_vars {J : Type*} [Fintype J] [DecidableEq ι]
    (u : K) (hu : u ≠ 0) (f : J → MvPolynomial ι K) (hf : ∀ j, f j ≠ 0)
    (ha : IsMultiaffine (C u * ∏ j, f j)) (i : ι)
    (hi : i ∈ (C u * ∏ j, f j).vars) : ∃! j, i ∈ (f j).vars := by
  obtain ⟨j, hj⟩ := (mem_vars_scalar_prod_iff u hu f hf i).mp hi
  refine ⟨j, hj, ?_⟩
  intro k hk
  by_contra hkj
  exact Finset.disjoint_left.mp (factors_pairwise_disjoint u hu f hf ha hkj) hk hj

/-- An actual finite irreducible factorization, with its nonzero constant unit
recorded explicitly and with no variable shared by two factors. -/
theorem exists_disjoint_irreducible_factorization [DecidableEq ι]
    (P : MvPolynomial ι K) (hP : P ≠ 0) (ha : IsMultiaffine P) :
    ∃ (n : ℕ) (u : K) (f : Fin n → MvPolynomial ι K),
      u ≠ 0 ∧ P = C u * ∏ j, f j ∧
      (∀ j, Irreducible (f j)) ∧ (∀ j, IsMultiaffine (f j)) ∧
      Pairwise (fun j k => Disjoint (f j).vars (f k).vars) := by
  classical
  obtain ⟨s, hs, v, hv⟩ := UniqueFactorizationMonoid.exists_prime_factors P hP
  obtain ⟨u, hu, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp v.isUnit
  let f : Fin s.toList.length → MvPolynomial ι K := s.toList.get
  have hf : ∀ j, Irreducible (f j) := by
    intro j
    exact (hs _ (Multiset.mem_toList.mp (List.get_mem _ j))).irreducible
  have hp : P = C u * ∏ j, f j := by
    rw [← List.prod_ofFn, List.ofFn_get, Multiset.prod_toList]
    rw [← he, mul_comm]
    exact hv.symm
  have hn : ∀ j, f j ≠ 0 := fun j => (hf j).ne_zero
  refine ⟨s.toList.length, u, f, isUnit_iff_ne_zero.mp hu, hp, hf, ?_, ?_⟩
  · apply factors_multiaffine u (isUnit_iff_ne_zero.mp hu) f hn
    rwa [← hp]
  · apply factors_pairwise_disjoint u (isUnit_iff_ne_zero.mp hu) f hn
    rwa [← hp]

/-- An absent dehomogenized variable has no coefficients with a positive
exponent at that port. It must not be counted as a nontrivial polynomial factor. -/
theorem coeff_zero_of_absent_variable {P : MvPolynomial ι K} {i : ι}
    (hi : i ∉ P.vars) (a : ι →₀ ℕ) (ha : a i ≠ 0) : P.coeff a = 0 := by
  by_contra h
  exact ha (mem_support_notMem_vars_zero (mem_support_iff.mpr h) hi)

/-- The exponent encoding used by the ordinary dehomogenized tensor polynomial. -/
noncomputable def booleanExponent [Fintype ι] (x : ι → Bool) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if x i then 1 else 0)

/-- An absent variable is exactly a fixed |0> unary factor in the Boolean
coefficient tensor. No absent port is silently discarded. -/
theorem absent_variable_computational_zero_factor [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι K) (i : ι) (hi : i ∉ P.vars) (x : ι → Bool) :
    P.coeff (booleanExponent x) = (if x i then (0 : K) else 1) *
      P.coeff (booleanExponent (Function.update x i false)) := by
  cases hx : x i
  · have he : Function.update x i false = x := by
      simpa only [hx] using Function.update_eq_self i x
    simp [he]
  · have hz : P.coeff (booleanExponent x) = 0 :=
      coeff_zero_of_absent_variable hi _ (by simp [booleanExponent, hx])
    simp [hz]

end AmplitudeNorm.MultiaffineFactors
