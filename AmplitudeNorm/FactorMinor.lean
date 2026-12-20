import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Localization.FractionRing

/-! # The local two-port algebra underlying the factor-minor criterion
This file does not assert tensor-factor partition or balanced-unitary-factor
classification. The local determinant and actual polynomial claims are explicit.
-/
namespace AmplitudeNorm.FactorMinor

open MvPolynomial
variable {K : Type*} [Field K]

/-- Coefficients ordered as constant, u, v, uv. -/
noncomputable def bilinear (a b c d : K) : MvPolynomial Bool K :=
  C a + C b * X false + C c * X true + C d * X false * X true

noncomputable def unaryAffine (i : Bool) (a b : K) : MvPolynomial Bool K := C a + C b * X i

def coefficientMatrix (a b c d : K) : Matrix (Fin 2) (Fin 2) K := !![a, c; b, d]

@[simp] theorem coefficientMatrix_det (a b c d : K) :
    (coefficientMatrix a b c d).det = a * d - b * c := by
  simp [coefficientMatrix, Matrix.det_fin_two, mul_comm]

/-- Vanishing determinant is exactly an outer-product coefficient decomposition,
including the zero matrix (so the precise rank bound is at most one). -/
theorem determinant_zero_iff_outer_coefficients (a b c d : K) :
    a * d - b * c = 0 ↔ ∃ p₀ p₁ q₀ q₁ : K,
      a = p₀ * q₀ ∧ b = p₁ * q₀ ∧ c = p₀ * q₁ ∧ d = p₁ * q₁ := by
  constructor
  · intro h
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · subst b
        exact ⟨c, d, 0, 1, by simp⟩
      · have hc : c = 0 := (mul_eq_zero.mp (by linear_combination -h : b * c = 0)).resolve_left hb
        subst c
        exact ⟨0, 1, b, d, by simp⟩
    · refine ⟨a, b, 1, c / a, by simp, by simp, ?_, ?_⟩
      · field_simp
      · rw [← mul_div_assoc]
        apply (eq_div_iff ha).mpr
        linear_combination h
  · rintro ⟨p₀, p₁, q₀, q₁, rfl, rfl, rfl, rfl⟩
    ring

theorem coefficientMatrix_det_zero_iff_outer (a b c d : K) :
    (coefficientMatrix a b c d).det = 0 ↔
      ∃ p q : Fin 2 → K, coefficientMatrix a b c d = fun i j => p i * q j := by
  rw [coefficientMatrix_det, determinant_zero_iff_outer_coefficients]
  constructor
  · rintro ⟨p₀, p₁, q₀, q₁, rfl, rfl, rfl, rfl⟩
    refine ⟨![p₀, p₁], ![q₀, q₁], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rintro ⟨p, q, h⟩
    refine ⟨p 0, p 1, q 0, q 1, ?_, ?_, ?_, ?_⟩
    · exact congrFun (congrFun h 0) 0
    · exact congrFun (congrFun h 1) 0
    · exact congrFun (congrFun h 0) 1
    · exact congrFun (congrFun h 1) 1

/-- The rank statement includes the zero matrix: determinant zero means rank ≤ 1. -/
theorem coefficientMatrix_det_zero_iff_rank_le_one (a b c d : K) :
    (coefficientMatrix a b c d).det = 0 ↔ (coefficientMatrix a b c d).rank ≤ 1 := by
  constructor
  · intro h
    obtain ⟨p, q, he⟩ := (coefficientMatrix_det_zero_iff_outer a b c d).mp h
    rw [he]
    exact Matrix.rank_vecMulVec_le p q
  · intro h
    by_contra hn
    have hr := Matrix.rank_of_det_ne_zero hn
    simp at hr
    omega

theorem bilinear_injective {a b c d a' b' c' d' : K}
    (h : bilinear a b c d = bilinear a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h00 := congrArg (eval (fun _ : Bool => (0 : K))) h
  have h10 := congrArg (eval (fun i : Bool => if i = false then (1 : K) else 0)) h
  have h01 := congrArg (eval (fun i : Bool => if i = true then (1 : K) else 0)) h
  have h11 := congrArg (eval (fun _ : Bool => (1 : K))) h
  simp [bilinear] at h00 h10 h01 h11
  refine ⟨h00, ?_, ?_, ?_⟩
  · linear_combination h10 - h00
  · linear_combination h01 - h00
  · linear_combination h11 - h10 - h01 + h00

theorem unaryAffine_mul (p₀ p₁ q₀ q₁ : K) :
    unaryAffine false p₀ p₁ * unaryAffine true q₀ q₁ =
      bilinear (p₀ * q₀) (p₁ * q₀) (p₀ * q₁) (p₁ * q₁) := by
  simp only [unaryAffine, bilinear, map_mul]
  ring

/-- Actual polynomial separation, not merely pointwise equality of functions. -/
theorem determinant_zero_iff_separated_affine (a b c d : K) :
    a * d - b * c = 0 ↔ ∃ p₀ p₁ q₀ q₁ : K,
      bilinear a b c d = unaryAffine false p₀ p₁ * unaryAffine true q₀ q₁ := by
  rw [determinant_zero_iff_outer_coefficients]
  constructor
  · rintro ⟨p₀, p₁, q₀, q₁, rfl, rfl, rfl, rfl⟩
    exact ⟨p₀, p₁, q₀, q₁, (unaryAffine_mul _ _ _ _).symm⟩
  · rintro ⟨p₀, p₁, q₀, q₁, h⟩
    rw [unaryAffine_mul] at h
    exact ⟨p₀, p₁, q₀, q₁, bilinear_injective h⟩

theorem unaryAffine_nonunit (i : Bool) (a b : K) (hb : b ≠ 0) :
    ¬ IsUnit (unaryAffine i a b) := by
  intro h
  have hm := h.map (eval (fun _ : Bool => -a / b))
  have he : eval (fun _ : Bool => -a / b) (unaryAffine i a b) = 0 := by
    simp only [unaryAffine, map_add, map_mul, eval_C, eval_X]
    field_simp
    ring
  rw [he] at hm
  exact not_isUnit_zero hm

/-- A genuinely two-variable irreducible bilinear polynomial has nonzero
coefficient determinant over its coefficient field. -/
theorem determinant_ne_zero_of_irreducible (a b c d : K)
    (hirr : Irreducible (bilinear a b c d))
    (hu : b ≠ 0 ∨ d ≠ 0) (hv : c ≠ 0 ∨ d ≠ 0) : a * d - b * c ≠ 0 := by
  intro hdet
  obtain ⟨p₀, p₁, q₀, q₁, ha, hb, hc, hd⟩ :=
    (determinant_zero_iff_outer_coefficients a b c d).mp hdet
  have hp : p₁ ≠ 0 := by
    intro h
    simp [h] at hb hd
    exact hu.elim (fun hn => hn hb) (fun hn => hn hd)
  have hq : q₁ ≠ 0 := by
    intro h
    simp [h] at hc hd
    exact hv.elim (fun hn => hn hc) (fun hn => hn hd)
  have he : bilinear a b c d = unaryAffine false p₀ p₁ * unaryAffine true q₀ q₁ := by
    rw [ha, hb, hc, hd, unaryAffine_mul]
  have hunits := hirr.isUnit_or_isUnit he
  exact hunits.elim (unaryAffine_nonunit false p₀ p₁ hp)
    (unaryAffine_nonunit true q₀ q₁ hq)

/-- A nonconstant irreducible multivariate polynomial over a UFD remains
irreducible over its coefficient fraction field. Nonconstancy proves that the
polynomial is not turned into a unit by localization; this is not an assumption
of irreducibility in the fraction field. -/
theorem irreducible_map_fractionField_of_nonconstant
    {R F σ : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (P : MvPolynomial σ R) (hP : Irreducible P)
    (hvar : ∃ i, 0 < P.degreeOf i) :
    Irreducible (MvPolynomial.map (algebraMap R F) P) := by
  let : Algebra (MvPolynomial σ R) (MvPolynomial σ F) := MvPolynomial.algebraMvPolynomial
  have hinj := IsFractionRing.injective R F
  have hn : MvPolynomial.map (algebraMap R F) P ≠ 0 := by
    simpa only [map_zero] using (MvPolynomial.map_injective (algebraMap R F) hinj).ne hP.ne_zero
  have hu : ¬ IsUnit (MvPolynomial.map (algebraMap R F) P) := by
    intro h
    obtain ⟨r, hr, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h
    obtain ⟨i, hi⟩ := hvar
    have hd : (MvPolynomial.map (algebraMap R F) P).degreeOf i = P.degreeOf i := by
      simp only [MvPolynomial.degreeOf, MvPolynomial.degrees_map_of_injective P hinj]
    rw [he, MvPolynomial.degreeOf_C] at hd
    omega
  have hp := (IsLocalization.toLocalizationMap
    ((nonZeroDivisors R).map (MvPolynomial.C (σ := σ)))
    (MvPolynomial σ F)).map_prime (irreducible_iff_prime.mp hP)
  exact (hp hn hu).irreducible

/-- Literal localization in the *other* variables of an actual polynomial.
The retained variables are the left summand and the localized variables the
right summand. Dependence on one retained variable prevents inversion. This is
stronger than the multiaffine special case and uses no localized-irreducibility
premise. -/
theorem irreducible_after_localizing_other_variables {σ τ : Type*}
    (P : MvPolynomial (σ ⊕ τ) K) (hP : Irreducible P)
    (hvar : ∃ i : σ, 0 < P.degreeOf (Sum.inl i)) :
    Irreducible (MvPolynomial.map
      (algebraMap (MvPolynomial τ K) (FractionRing (MvPolynomial τ K)))
      (MvPolynomial.sumAlgEquiv K σ τ P)) := by
  classical
  let e := MvPolynomial.sumAlgEquiv K σ τ
  have hnoconst : ∀ r : MvPolynomial τ K, e P ≠ C r := by
    intro r he
    have hr : e (MvPolynomial.rename Sum.inr r) = C r := by
      have h := DFunLike.congr_fun (MvPolynomial.sumAlgEquiv_comp_rename_inr K σ τ) r
      exact h
    have hpr : P = MvPolynomial.rename Sum.inr r := e.injective (he.trans hr.symm)
    obtain ⟨i, hi⟩ := hvar
    have hm : Sum.inl i ∈ P.vars :=
      MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr (Nat.ne_of_gt hi)
    rw [hpr] at hm
    obtain ⟨j, hj, heq⟩ := MvPolynomial.mem_vars_rename Sum.inr r hm
    cases heq
  apply irreducible_map_fractionField_of_nonconstant
  · exact hP.map e.toMulEquiv
  · by_contra h
    push Not at h
    have hz : (e P).vars = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi) (Nat.eq_zero_of_le_zero (h i))
    exact hnoconst _ (MvPolynomial.vars_eq_empty_iff_eq_C.mp hz)

end AmplitudeNorm.FactorMinor
