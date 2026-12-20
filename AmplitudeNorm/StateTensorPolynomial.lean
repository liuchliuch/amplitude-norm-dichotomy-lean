import AmplitudeNorm.MultiaffineFactors

namespace AmplitudeNorm.StateTensorPolynomial
open MvPolynomial
open MultiaffineFactors
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The dehomogenized polynomial of an actual Boolean coefficient tensor. -/
noncomputable def tensorPolynomial (v : (ι → Bool) → K) : MvPolynomial ι K :=
  ∑ x, monomial (booleanExponent x) (v x)

omit [DecidableEq ι] in
@[simp] theorem booleanExponent_apply (x : ι → Bool) (i : ι) :
    booleanExponent x i = if x i then 1 else 0 := by
  simp [booleanExponent]

theorem booleanExponent_injective : Function.Injective (booleanExponent (ι := ι)) := by
  intro x y h
  funext i
  have hi := congrArg (fun a : ι →₀ ℕ => a i) h
  simp only [booleanExponent_apply] at hi
  cases hx : x i <;> cases hy : y i <;> simp_all

@[simp] theorem coeff_tensorPolynomial (v : (ι → Bool) → K) (x : ι → Bool) :
    (tensorPolynomial v).coeff (booleanExponent x) = v x := by
  classical
  simp [tensorPolynomial, coeff_monomial, booleanExponent_injective.eq_iff]

theorem coeff_tensorPolynomial_eq_zero (v : (ι → Bool) → K) (a : ι →₀ ℕ)
    (ha : ∀ x, booleanExponent x ≠ a) : (tensorPolynomial v).coeff a = 0 := by
  classical
  simp [tensorPolynomial, coeff_monomial, ha]

/-- Every tensor polynomial is multiaffine, without a nonzero assumption. -/
theorem tensorPolynomial_multiaffine (v : (ι → Bool) → K) :
    IsMultiaffine (tensorPolynomial v) := by
  intro i
  apply degreeOf_le_iff.mpr
  intro a ha
  have hn : (tensorPolynomial v).coeff a ≠ 0 := mem_support_iff.mp ha
  have hex : ∃ x, booleanExponent x = a := by
    by_contra h
    push Not at h
    exact hn (coeff_tensorPolynomial_eq_zero v a h)
  obtain ⟨x, rfl⟩ := hex
  simp only [booleanExponent_apply]
  split <;> omega

/-- Every exponent occurring in a multiaffine polynomial is Boolean. -/
theorem exists_booleanExponent_of_mem_support (P : MvPolynomial ι K)
    (hP : IsMultiaffine P) (a : ι →₀ ℕ) (ha : a ∈ P.support) :
    ∃ x, booleanExponent x = a := by
  classical
  refine ⟨fun i => decide (a i = 1), ?_⟩
  ext i
  have hle := (le_degreeOf_of_mem_support i ha).trans (hP i)
  simp only [booleanExponent_apply]
  split <;> simp_all <;> omega

/-- Coefficients at Boolean exponents recover the entire multiaffine polynomial. -/
theorem tensorPolynomial_coeff (P : MvPolynomial ι K) (hP : IsMultiaffine P) :
    tensorPolynomial (fun x => P.coeff (booleanExponent x)) = P := by
  classical
  ext a
  by_cases h : ∃ x, booleanExponent x = a
  · obtain ⟨x, rfl⟩ := h
    exact coeff_tensorPolynomial _ x
  · have ha : ∀ x, booleanExponent x ≠ a := by simpa using h
    rw [coeff_tensorPolynomial_eq_zero _ a ha]
    symm
    apply notMem_support_iff.mp
    intro hs
    exact h (exists_booleanExponent_of_mem_support P hP a hs)

/-- The Boolean tensor is determined by its dehomogenized polynomial. -/
theorem tensorPolynomial_injective : Function.Injective (tensorPolynomial (K := K) (ι := ι)) := by
  intro v w h
  funext x
  have hc := congrArg (fun P : MvPolynomial ι K => P.coeff (booleanExponent x)) h
  simpa using hc

/-- An actual equivalence, rather than an assumed correspondence, between
Boolean coefficient tensors and multiaffine polynomials. -/
noncomputable def tensorMultiaffineEquiv :
    ((ι → Bool) → K) ≃ {P : MvPolynomial ι K // IsMultiaffine P} where
  toFun v := ⟨tensorPolynomial v, tensorPolynomial_multiaffine v⟩
  invFun P := fun x => P.val.coeff (booleanExponent x)
  left_inv v := by funext x; exact coeff_tensorPolynomial v x
  right_inv P := by apply Subtype.ext; exact tensorPolynomial_coeff P.val P.property

end AmplitudeNorm.StateTensorPolynomial
