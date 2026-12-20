import AmplitudeNorm.FactorMinor

namespace AmplitudeNorm.BinaryCoefficients
open MvPolynomial
variable {R : Type*} [CommRing R]
noncomputable def a (P : MvPolynomial Bool R) := P.coeff 0
noncomputable def b (P : MvPolynomial Bool R) := P.coeff (Finsupp.single false 1)
noncomputable def c (P : MvPolynomial Bool R) := P.coeff (Finsupp.single true 1)
noncomputable def d (P : MvPolynomial Bool R) := P.coeff (Finsupp.single false 1 + Finsupp.single true 1)
noncomputable def polynomialDet (P : MvPolynomial Bool R) := a P * d P - b P * c P

theorem polynomialDet_map {S : Type*} [CommRing S] (φ : R →+* S)
    (P : MvPolynomial Bool R) : polynomialDet (map φ P) = φ (polynomialDet P) := by
  simp [polynomialDet, a, b, c, d, coeff_map]

theorem polynomialDet_C_mul (r : R) (P : MvPolynomial Bool R) :
    polynomialDet (C r * P) = r ^ 2 * polynomialDet P := by
  simp only [polynomialDet, a, b, c, d, coeff_C_mul]
  ring

lemma support_cases (P : MvPolynomial Bool R) (h : ∀ i, P.degreeOf i ≤ 1)
    (m : Bool →₀ ℕ) (hm : m ∈ P.support) :
    m = 0 ∨ m = Finsupp.single false 1 ∨ m = Finsupp.single true 1 ∨
      m = Finsupp.single false 1 + Finsupp.single true 1 := by
  have hf := (monomial_le_degreeOf false hm).trans (h false)
  have ht := (monomial_le_degreeOf true hm).trans (h true)
  have hf' : m false = 0 ∨ m false = 1 := by omega
  have ht' : m true = 0 ∨ m true = 1 := by omega
  rcases hf' with hf' | hf' <;> rcases ht' with ht' | ht'
  · left; ext i; cases i <;> simp_all
  · right; right; left; ext i; cases i <;> simp_all
  · right; left; ext i; cases i <;> simp_all
  · right; right; right; ext i; cases i <;> simp_all

theorem reconstruction (P : MvPolynomial Bool R) (h : ∀ i, P.degreeOf i ≤ 1) :
    P = C (a P) + C (b P) * X false + C (c P) * X true +
      C (d P) * X false * X true := by
  classical
  have hs (m : Bool →₀ ℕ) (hm : m ∉ ({0, Finsupp.single false 1,
      Finsupp.single true 1, Finsupp.single false 1 + Finsupp.single true 1} : Finset _)) :
      P.coeff m = 0 := by
    by_contra hn
    have := support_cases P h m (mem_support_iff.mpr hn)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    tauto
  ext m
  simp only [a, b, c, d, C_apply, X, monomial_mul_monomial, zero_add, mul_one]
  by_cases h0 : m = 0
  · subst m; simp [Finsupp.ext_iff]
  by_cases hf : m = Finsupp.single false 1
  · subst m; simp [Finsupp.ext_iff]
  by_cases ht : m = Finsupp.single true 1
  · subst m; simp [Finsupp.ext_iff]
  by_cases hft : m = Finsupp.single false 1 + Finsupp.single true 1
  · subst m; simp [Finsupp.ext_iff]
  rw [hs m (by simp [h0, hf, ht, hft])]
  simp [Ne.symm h0, Ne.symm hf, Ne.symm ht, Ne.symm hft]

noncomputable abbrev coeff00 := @a
noncomputable abbrev coeff10 := @b
noncomputable abbrev coeff01 := @c
noncomputable abbrev coeff11 := @d

theorem mem_vars_false_iff (P : MvPolynomial Bool R) (h : ∀ i, P.degreeOf i ≤ 1) :
    false ∈ P.vars ↔ b P ≠ 0 ∨ d P ≠ 0 := by
  rw [mem_vars_iff_mem_support]
  constructor
  · rintro ⟨m, hm, hi⟩
    rcases support_cases P h m hm with rfl | rfl | rfl | rfl
    · simp at hi
    · exact Or.inl (mem_support_iff.mp hm)
    · simp at hi
    · exact Or.inr (mem_support_iff.mp hm)
  · rintro (hb | hd)
    · exact ⟨_, mem_support_iff.mpr hb, by simp⟩
    · exact ⟨_, mem_support_iff.mpr hd, by simp⟩

theorem mem_vars_true_iff (P : MvPolynomial Bool R) (h : ∀ i, P.degreeOf i ≤ 1) :
    true ∈ P.vars ↔ c P ≠ 0 ∨ d P ≠ 0 := by
  rw [mem_vars_iff_mem_support]
  constructor
  · rintro ⟨m, hm, hi⟩
    rcases support_cases P h m hm with rfl | rfl | rfl | rfl
    · simp at hi
    · simp at hi
    · exact Or.inl (mem_support_iff.mp hm)
    · exact Or.inr (mem_support_iff.mp hm)
  · rintro (hc | hd)
    · exact ⟨_, mem_support_iff.mpr hc, by simp⟩
    · exact ⟨_, mem_support_iff.mpr hd, by simp⟩

 theorem reconstruction_bilinear {K : Type*} [Field K] (P : MvPolynomial Bool K)
    (h : ∀ i, P.degreeOf i ≤ 1) :
    P = FactorMinor.bilinear (a P) (b P) (c P) (d P) := reconstruction P h

@[simp] theorem polynomialDet_expansion (w x y z : R) :
    polynomialDet (C w + C x * X false + C y * X true + C z * X false * X true) =
      w * z - x * y := by
  simp only [polynomialDet, a, b, c, d, C_apply, X, monomial_mul_monomial,
    zero_add, mul_one]
  simp [Finsupp.ext_iff]

@[simp] theorem polynomialDet_bilinear {K : Type*} [Field K] (w x y z : K) :
    polynomialDet (FactorMinor.bilinear w x y z) = w*z-x*y :=
  polynomialDet_expansion w x y z

theorem det_zero_of_mul_independent (Q T : MvPolynomial Bool R)
    (hQ : ∀ i, Q.degreeOf i ≤ 1) (hT : ∀ i, T.degreeOf i ≤ 1)
    (hq : true ∉ Q.vars) (ht : false ∉ T.vars) : polynomialDet (Q*T) = 0 := by
  have hq' : c Q = 0 ∧ d Q = 0 := by
    simpa only [mem_vars_true_iff Q hQ, not_or, not_not] using hq
  have ht' : b T = 0 ∧ d T = 0 := by
    simpa only [mem_vars_false_iff T hT, not_or, not_not] using ht
  have eqQ : Q = C (a Q) + C (b Q)*X false := by
    simpa [hq'.1, hq'.2] using reconstruction Q hQ
  have eqT : T = C (a T) + C (c T)*X true := by
    simpa [ht'.1, ht'.2] using reconstruction T hT
  have he : Q*T = C (a Q*a T) + C (b Q*a T)*X false +
      C (a Q*c T)*X true + C (b Q*c T)*X false*X true := by
    calc
      Q*T = (C (a Q) + C (b Q)*X false)*(C (a T) + C (c T)*X true) := congrArg₂ (· * ·) eqQ eqT
      _ = _ := by simp only [map_mul]; ring
  rw [he, polynomialDet_expansion]
  ring
end AmplitudeNorm.BinaryCoefficients
