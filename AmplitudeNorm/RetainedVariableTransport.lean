import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

namespace AmplitudeNorm.RetainedVariableTransport
open MvPolynomial
variable {K σ τ : Type*} [CommSemiring K]

lemma coeff_coeff_sumAlgEquiv (P : MvPolynomial (σ ⊕ τ) K)
    (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    ((sumAlgEquiv K σ τ P).coeff a).coeff b = P.coeff (a.sumElim b) := by
  change (AddMonoidAlgebra.domCongr K K Finsupp.sumFinsuppAddEquivProdFinsupp P).coeff (a, b) = _
  rw [AddMonoidAlgebra.coeff_domCongr]
  rfl

theorem degreeOf_sumAlgEquiv (P : MvPolynomial (σ ⊕ τ) K) (i : σ) :
    degreeOf i (sumAlgEquiv K σ τ P) = degreeOf (Sum.inl i) P := by
  classical
  apply Nat.le_antisymm
  · apply degreeOf_le_iff.mpr
    intro a ha
    obtain ⟨b, hb⟩ : ∃ b, ((sumAlgEquiv K σ τ P).coeff a).coeff b ≠ 0 := by
      by_contra h
      have hz : (sumAlgEquiv K σ τ P).coeff a = 0 := by
        ext b
        simpa using not_exists.mp h b
      exact (mem_support_iff.mp ha) hz
    rw [coeff_coeff_sumAlgEquiv] at hb
    exact degreeOf_le_iff.mp (le_refl (degreeOf (Sum.inl i) P))
      (a.sumElim b) (mem_support_iff.mpr hb)
  · apply degreeOf_le_iff.mpr
    intro d hd
    let a := (Finsupp.sumFinsuppAddEquivProdFinsupp d).1
    let b := (Finsupp.sumFinsuppAddEquivProdFinsupp d).2
    have hab : a.sumElim b = d := Finsupp.sumFinsuppAddEquivProdFinsupp.symm_apply_apply d
    have ha : a ∈ (sumAlgEquiv K σ τ P).support := by
      apply mem_support_iff.mpr
      intro hz
      have hh := coeff_coeff_sumAlgEquiv P a b
      rw [hz, hab] at hh
      exact mem_support_iff.mp hd hh.symm
    exact degreeOf_le_iff.mp (le_refl (degreeOf i (sumAlgEquiv K σ τ P))) a ha

theorem mem_vars_sumAlgEquiv [DecidableEq σ] [DecidableEq (σ ⊕ τ)]
    (P : MvPolynomial (σ ⊕ τ) K) (i : σ) :
    i ∈ (sumAlgEquiv K σ τ P).vars ↔ Sum.inl i ∈ P.vars := by
  simp only [mem_vars_iff_degreeOf_ne_zero, degreeOf_sumAlgEquiv]

theorem retained_multiaffine (P : MvPolynomial (σ ⊕ τ) K)
    (h : ∀ i, degreeOf (Sum.inl i) P ≤ 1) :
    ∀ i, degreeOf i (sumAlgEquiv K σ τ P) ≤ 1 := by
  simpa only [degreeOf_sumAlgEquiv] using h

theorem degreeOf_map_injective {S : Type*} [CommSemiring S]
    (f : K →+* S) (hf : Function.Injective f) (P : MvPolynomial σ K) (i : σ) :
    degreeOf i (map f P) = degreeOf i P := by
  classical
  simp only [degreeOf, degrees_map_of_injective P hf]

section Field
variable {F : Type*} [Field F]

/-- View the retained variables as polynomials over the fraction field of all other variables. -/
noncomputable def localizeRetained (P : MvPolynomial (σ ⊕ τ) F) :
    MvPolynomial σ (FractionRing (MvPolynomial τ F)) :=
  map (algebraMap (MvPolynomial τ F) (FractionRing (MvPolynomial τ F)))
    (sumAlgEquiv F σ τ P)

theorem degreeOf_localizeRetained (P : MvPolynomial (σ ⊕ τ) F) (i : σ) :
    degreeOf i (localizeRetained P) = degreeOf (Sum.inl i) P := by
  rw [localizeRetained, degreeOf_map_injective _ (IsFractionRing.injective _ _),
    degreeOf_sumAlgEquiv]

theorem localizeRetained_injective :
    Function.Injective (localizeRetained : MvPolynomial (σ ⊕ τ) F → _) :=
  (map_injective _ (IsFractionRing.injective _ _)).comp (sumAlgEquiv F σ τ).injective

@[simp] theorem localizeRetained_eq_zero (P : MvPolynomial (σ ⊕ τ) F) :
    localizeRetained P = 0 ↔ P = 0 := by
  have hz : localizeRetained (0 : MvPolynomial (σ ⊕ τ) F) = 0 := by
    simp [localizeRetained]
  rw [← hz, localizeRetained_injective.eq_iff]

theorem mem_vars_localizeRetained [DecidableEq σ] [DecidableEq (σ ⊕ τ)]
    (P : MvPolynomial (σ ⊕ τ) F) (i : σ) :
    i ∈ (localizeRetained P).vars ↔ Sum.inl i ∈ P.vars := by
  simp only [mem_vars_iff_degreeOf_ne_zero, degreeOf_localizeRetained]

theorem localizeRetained_multiaffine (P : MvPolynomial (σ ⊕ τ) F)
    (h : ∀ i, degreeOf (Sum.inl i) P ≤ 1) :
    ∀ i, degreeOf i (localizeRetained P) ≤ 1 := by
  simpa only [degreeOf_localizeRetained] using h

end Field
/-- Separate two distinct variables from every other variable. -/
noncomputable def retainedEquiv {ι : Type*} (i j : ι) (hij : i ≠ j) :
    Bool ⊕ {x : ι // x ≠ i ∧ x ≠ j} ≃ ι := by
  classical
  exact {
    toFun := Sum.elim (fun b => if b then j else i) Subtype.val
    invFun := fun x => if hi : x = i then Sum.inl false
      else if hj : x = j then Sum.inl true else Sum.inr ⟨x, hi, hj⟩
    left_inv := by
      intro x
      rcases x with b | ⟨x, hxi, hxj⟩
      · cases b <;> simp [Ne.symm hij]
      · simp [hxi, hxj]
    right_inv := by
      intro x
      by_cases hi : x = i
      · simp [hi]
      · by_cases hj : x = j
        · simp [hj, Ne.symm hij]
        · simp [hi, hj] }

@[simp] theorem retainedEquiv_false {ι : Type*} (i j : ι) (hij : i ≠ j) :
    retainedEquiv i j hij (Sum.inl false) = i := rfl

@[simp] theorem retainedEquiv_true {ι : Type*} (i j : ι) (hij : i ≠ j) :
    retainedEquiv i j hij (Sum.inl true) = j := rfl

@[simp] theorem retainedEquiv_other {ι : Type*} (i j : ι) (hij : i ≠ j)
    (x : {x : ι // x ≠ i ∧ x ≠ j}) :
    retainedEquiv i j hij (Sum.inr x) = x.val := rfl

theorem degreeOf_rename_retainedEquiv {ι : Type*} (i j : ι) (hij : i ≠ j)
    (P : MvPolynomial ι K) (b : Bool) :
    degreeOf (Sum.inl b) (rename (retainedEquiv i j hij).symm P) =
      degreeOf (if b then j else i) P := by
  change degreeOf (Sum.inl b) (rename (retainedEquiv i j hij).symm P) =
    degreeOf (retainedEquiv i j hij (Sum.inl b)) P
  simpa only [Equiv.symm_apply_apply] using degreeOf_rename_of_injective (retainedEquiv i j hij).symm.injective
    (retainedEquiv i j hij (Sum.inl b))

end AmplitudeNorm.RetainedVariableTransport
