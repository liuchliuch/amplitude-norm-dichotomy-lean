import AmplitudeNorm.FactorMinor
import AmplitudeNorm.MultiaffineFactors
import AmplitudeNorm.BinaryCoefficients
import AmplitudeNorm.RetainedVariableTransport

/-! # Symbolic two-port minors and actual multiaffine irreducible factors
-/
namespace AmplitudeNorm.TensorFactorMinor

open MvPolynomial
variable {K : Type*} [Field K]

/-- A chosen indexed factor and its literal complementary product. -/
theorem split_indexed_product {J ι : Type*} [Fintype J]
    (u : K) (f : J → MvPolynomial ι K) (j : J) :
    ∃ R : MvPolynomial ι K, C u * ∏ k, f k = f j * R := by
  classical
  refine ⟨C u * ∏ k ∈ Finset.univ.erase j, f k, ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  ring

/-- If a factor uses both retained variables, multiaffinity forces its
complement to be a constant. -/
theorem complement_constant_of_both_vars
    (Q R : MvPolynomial Bool K) (hn : Q * R ≠ 0)
    (ha : MultiaffineFactors.IsMultiaffine (Q * R))
    (hf : false ∈ Q.vars) (ht : true ∈ Q.vars) : R = C (R.coeff 0) := by
  have hd := MultiaffineFactors.disjoint_vars_of_mul_multiaffine hn ha
  apply vars_eq_empty_iff_eq_C.mp
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  cases i
  · exact Finset.disjoint_left.mp hd hf hi
  · exact Finset.disjoint_left.mp hd ht hi

open BinaryCoefficients

/-- Irreducible two-port polynomials using both ports have nonzero minor. -/
theorem polynomialDet_ne_zero_of_irreducible
    (Q : MvPolynomial Bool K) (ha : MultiaffineFactors.IsMultiaffine Q)
    (hirr : Irreducible Q) (hf : false ∈ Q.vars) (ht : true ∈ Q.vars) :
    polynomialDet Q ≠ 0 := by
  have he := reconstruction_bilinear Q ha
  have hb := (mem_vars_false_iff Q ha).mp hf
  have hc := (mem_vars_true_iff Q ha).mp ht
  exact FactorMinor.determinant_ne_zero_of_irreducible _ _ _ _
    (he ▸ hirr) hb hc

/-- A nonzero minor genuinely retains both variables. -/
theorem both_vars_of_polynomialDet_ne_zero
    (Q : MvPolynomial Bool K) (ha : MultiaffineFactors.IsMultiaffine Q)
    (hd : polynomialDet Q ≠ 0) : false ∈ Q.vars ∧ true ∈ Q.vars := by
  constructor
  · rw [mem_vars_false_iff Q ha]
    by_contra h
    push Not at h
    exact hd (by simp [polynomialDet, h.1, h.2])
  · rw [mem_vars_true_iff Q ha]
    by_contra h
    push Not at h
    exact hd (by simp [polynomialDet, h.1, h.2])

/-- A shared irreducible factor suffices: its complementary factor is constant
in the retained variables, so the full determinant scales by a nonzero square. -/
theorem polynomialDet_ne_zero_of_shared_factor
    (Q R : MvPolynomial Bool K) (hn : Q * R ≠ 0)
    (ha : MultiaffineFactors.IsMultiaffine (Q * R))
    (hirr : Irreducible Q) (hf : false ∈ Q.vars) (ht : true ∈ Q.vars) :
    polynomialDet (Q * R) ≠ 0 := by
  have hQa : MultiaffineFactors.IsMultiaffine Q :=
    MultiaffineFactors.multiaffine_of_dvd hn ha (dvd_mul_right _ _)
  have hdet := polynomialDet_ne_zero_of_irreducible Q hQa hirr hf ht
  have he := complement_constant_of_both_vars Q R hn ha hf ht
  have hr : R.coeff 0 ≠ 0 := by
    intro h
    have hz : R = 0 := by simpa [h] using he
    exact right_ne_zero_of_mul hn hz
  rw [he, mul_comm, polynomialDet_C_mul]
  exact mul_ne_zero (pow_ne_zero _ hr) hdet

/-- Field-level synthesis for an actual scalar-times-product presentation.
The constant factors need not be irreducible. This lemma is subsequently
instantiated by localization of the actual source irreducible factors. -/
theorem polynomialDet_ne_zero_iff_shared_factor
    {J : Type*} [Fintype J] (u : K) (hu : u ≠ 0)
    (f : J → MvPolynomial Bool K) (hn : ∀ j, f j ≠ 0)
    (hi : ∀ j, (f j).vars.Nonempty → Irreducible (f j))
    (ha : MultiaffineFactors.IsMultiaffine (C u * ∏ j, f j)) :
    polynomialDet (C u * ∏ j, f j) ≠ 0 ↔
      ∃ j, false ∈ (f j).vars ∧ true ∈ (f j).vars := by
  classical
  have hprod : C u * ∏ j, f j ≠ 0 :=
    mul_ne_zero (by simpa using hu) (Finset.prod_ne_zero_iff.mpr (by simpa using hn))
  constructor
  · intro hd
    have hfalse := (both_vars_of_polynomialDet_ne_zero _ ha hd).1
    obtain ⟨j, hj⟩ := (MultiaffineFactors.mem_vars_scalar_prod_iff u hu f hn false).mp hfalse
    refine ⟨j, hj, ?_⟩
    by_contra htrue
    obtain ⟨R, he⟩ := split_indexed_product u f j
    have hQR : f j * R ≠ 0 := he ▸ hprod
    have hma : MultiaffineFactors.IsMultiaffine (f j * R) := he ▸ ha
    have hR : false ∉ R.vars := by
      intro h
      exact Finset.disjoint_left.mp
        (MultiaffineFactors.disjoint_vars_of_mul_multiaffine hQR hma) hj h
    have hfa := MultiaffineFactors.multiaffine_of_dvd hQR hma (dvd_mul_right (f j) R)
    have hRa := MultiaffineFactors.multiaffine_of_dvd hQR hma (dvd_mul_left R (f j))
    apply hd
    rw [he]
    exact det_zero_of_mul_independent (f j) R hfa hRa htrue hR
  · rintro ⟨j, hf, ht⟩
    obtain ⟨R, he⟩ := split_indexed_product u f j
    rw [he]
    exact polynomialDet_ne_zero_of_shared_factor (f j) R (he ▸ hprod) (he ▸ ha)
      (hi j ⟨false, hf⟩) hf ht

section Symbolic
variable {τ : Type*}

/-- Regroup the other variables as coefficient polynomials. -/
noncomputable def retainedPolynomial (P : MvPolynomial (Bool ⊕ τ) K) :
    MvPolynomial Bool (MvPolynomial τ K) := sumAlgEquiv K Bool τ P

/-- The literal symbolic two-port coefficient determinant, a polynomial in the
remaining variables, before passage to the coefficient fraction field. -/
noncomputable def symbolicDet (P : MvPolynomial (Bool ⊕ τ) K) : MvPolynomial τ K :=
  polynomialDet (retainedPolynomial P)

/-- The actual two-by-two symbolic coefficient matrix, with row recording the
first retained bit and column the second retained bit. -/
noncomputable def symbolicCoefficientMatrix (P : MvPolynomial (Bool ⊕ τ) K) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial τ K) :=
  let Q := retainedPolynomial P
  !![a Q, c Q; b Q, d Q]

theorem symbolicCoefficientMatrix_det (P : MvPolynomial (Bool ⊕ τ) K) :
    (symbolicCoefficientMatrix P).det = symbolicDet P := by
  simp [symbolicCoefficientMatrix, symbolicDet, polynomialDet, Matrix.det_fin_two, mul_comm]

/-- Exact symbolic reconstruction after keeping two ports; no numerical
specialization or pointwise polynomial identity is used. -/
theorem retainedPolynomial_reconstruction (P : MvPolynomial (Bool ⊕ τ) K)
    (ha : MultiaffineFactors.IsMultiaffine P) :
    retainedPolynomial P = C (a (retainedPolynomial P)) +
      C (b (retainedPolynomial P)) * X false +
      C (c (retainedPolynomial P)) * X true +
      C (d (retainedPolynomial P)) * X false * X true := by
  apply reconstruction
  intro i
  rw [retainedPolynomial, RetainedVariableTransport.degreeOf_sumAlgEquiv]
  exact ha _

/-- Actual coefficient localization, composed with variable regrouping. -/
noncomputable def localizeTwoPorts : MvPolynomial (Bool ⊕ τ) K →+*
    MvPolynomial Bool (FractionRing (MvPolynomial τ K)) :=
  (MvPolynomial.map (algebraMap (MvPolynomial τ K) (FractionRing (MvPolynomial τ K)))).comp
    (MvPolynomial.sumAlgEquiv K Bool τ).toRingEquiv.toRingHom

theorem localizeTwoPorts_injective :
    Function.Injective (localizeTwoPorts (K := K) (τ := τ)) :=
  (MvPolynomial.map_injective _ (IsFractionRing.injective _ _)).comp
    (MvPolynomial.sumAlgEquiv K Bool τ).injective

theorem degreeOf_localizeTwoPorts (P : MvPolynomial (Bool ⊕ τ) K) (i : Bool) :
    (localizeTwoPorts P).degreeOf i = P.degreeOf (Sum.inl i) := by
  change (MvPolynomial.map _ (sumAlgEquiv K Bool τ P)).degreeOf i = _
  calc
    _ = (sumAlgEquiv K Bool τ P).degreeOf i := by
      simp only [degreeOf, degrees_map_of_injective _ (IsFractionRing.injective _ _)]
    _ = _ := RetainedVariableTransport.degreeOf_sumAlgEquiv P i

theorem mem_vars_localizeTwoPorts (P : MvPolynomial (Bool ⊕ τ) K) (i : Bool) :
    i ∈ (localizeTwoPorts P).vars ↔ Sum.inl i ∈ P.vars := by
  rw [mem_vars_iff_degreeOf_ne_zero, mem_vars_iff_degreeOf_ne_zero, degreeOf_localizeTwoPorts]

theorem localizeTwoPorts_C (u : K) :
    localizeTwoPorts (τ := τ) (C u) =
      C (algebraMap (MvPolynomial τ K) (FractionRing (MvPolynomial τ K)) (C u)) := by
  simp [localizeTwoPorts]

theorem polynomialDet_localizeTwoPorts (P : MvPolynomial (Bool ⊕ τ) K) :
    polynomialDet (localizeTwoPorts P) =
      algebraMap (MvPolynomial τ K) (FractionRing (MvPolynomial τ K)) (symbolicDet P) :=
  polynomialDet_map _ _

/-- Complete dehomogenized factor-minor equivalence for two named retained
ports and any actual irreducible factor list of a multiaffine polynomial.
The determinant lives in the original polynomial ring of all other ports.
Neither localized irreducibility nor a factor-minor premise is assumed. -/
theorem symbolicDet_ne_zero_iff_same_irreducible_factor
    {J : Type*} [Fintype J]
    (P : MvPolynomial (Bool ⊕ τ) K)
    (ha : MultiaffineFactors.IsMultiaffine P)
    (u : K) (hu : u ≠ 0) (f : J → MvPolynomial (Bool ⊕ τ) K)
    (hirr : ∀ j, Irreducible (f j)) (hprod : P = C u * ∏ j, f j) :
    symbolicDet P ≠ 0 ↔
      ∃ j, Sum.inl false ∈ (f j).vars ∧ Sum.inl true ∈ (f j).vars := by
  classical
  let F := FractionRing (MvPolynomial τ K)
  let uF : F := algebraMap (MvPolynomial τ K) F (C u)
  let fF : J → MvPolynomial Bool F := fun j => localizeTwoPorts (f j)
  have huF : uF ≠ 0 := by
    have hcu : (C u : MvPolynomial τ K) ≠ 0 := by simpa using hu
    simpa only [uF, map_zero] using (IsFractionRing.injective (MvPolynomial τ K) F).ne hcu
  have hfF : ∀ j, fF j ≠ 0 := by
    intro j
    simpa only [map_zero] using localizeTwoPorts_injective.ne (hirr j).ne_zero
  have hprodF : localizeTwoPorts P = C uF * ∏ j, fF j := by
    rw [hprod, map_mul, map_prod, localizeTwoPorts_C]
  have haF : MultiaffineFactors.IsMultiaffine (localizeTwoPorts P) := by
    intro i
    rw [degreeOf_localizeTwoPorts]
    exact ha _
  have hiF : ∀ j, (fF j).vars.Nonempty → Irreducible (fF j) := by
    intro j h
    obtain ⟨i, hi⟩ := h
    apply FactorMinor.irreducible_after_localizing_other_variables (f j) (hirr j)
    refine ⟨i, Nat.pos_of_ne_zero ?_⟩
    exact mem_vars_iff_degreeOf_ne_zero.mp ((mem_vars_localizeTwoPorts (f j) i).mp hi)
  have hfield := polynomialDet_ne_zero_iff_shared_factor uF huF fF hfF hiF (hprodF ▸ haF)
  have hmap : symbolicDet P ≠ 0 ↔ polynomialDet (localizeTwoPorts P) ≠ 0 := by
    rw [polynomialDet_localizeTwoPorts]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).symm
  rw [hmap, hprodF, hfield]
  constructor
  · rintro ⟨j, hj, hk⟩
    exact ⟨j, (mem_vars_localizeTwoPorts (f j) false).mp hj,
      (mem_vars_localizeTwoPorts (f j) true).mp hk⟩
  · rintro ⟨j, hj, hk⟩
    exact ⟨j, (mem_vars_localizeTwoPorts (f j) false).mpr hj,
      (mem_vars_localizeTwoPorts (f j) true).mpr hk⟩

end Symbolic
section ArbitraryPorts
variable {ι : Type*}

/-- The symbolic coefficient determinant for any two distinct original ports.
Its variables are precisely the other original ports. -/
noncomputable def symbolicMinor (i j : ι) (hij : i ≠ j) (P : MvPolynomial ι K) :
    MvPolynomial {x : ι // x ≠ i ∧ x ≠ j} K :=
  symbolicDet (rename (RetainedVariableTransport.retainedEquiv i j hij).symm P)

/-- Literal coefficient matrix for arbitrary distinct original ports. -/
noncomputable def twoPortCoefficientMatrix (i j : ι) (hij : i ≠ j)
    (P : MvPolynomial ι K) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial {x : ι // x ≠ i ∧ x ≠ j} K) :=
  symbolicCoefficientMatrix (rename (RetainedVariableTransport.retainedEquiv i j hij).symm P)

theorem twoPortCoefficientMatrix_det (i j : ι) (hij : i ≠ j) (P : MvPolynomial ι K) :
    (twoPortCoefficientMatrix i j hij P).det = symbolicMinor i j hij P :=
  symbolicCoefficientMatrix_det _

/-- Full dehomogenized factor-minor criterion for arbitrary distinct ports and
an actual irreducible factorization. The ports may be absent: in that case both
sides are false, consistently with the fixed-computational-unary lemma. -/
theorem symbolicMinor_ne_zero_iff_same_irreducible_factor
    {J : Type*} [Fintype J]
    (P : MvPolynomial ι K) (ha : MultiaffineFactors.IsMultiaffine P)
    (u : K) (hu : u ≠ 0) (f : J → MvPolynomial ι K)
    (hirr : ∀ k, Irreducible (f k)) (hprod : P = C u * ∏ k, f k)
    (i j : ι) (hij : i ≠ j) :
    symbolicMinor i j hij P ≠ 0 ↔ ∃ k, i ∈ (f k).vars ∧ j ∈ (f k).vars := by
  classical
  let e := RetainedVariableTransport.retainedEquiv i j hij
  let ρ := MvPolynomial.renameEquiv K e.symm
  have ha' : MultiaffineFactors.IsMultiaffine (ρ P) := by
    intro x
    have hx : (ρ P).degreeOf x = P.degreeOf (e x) := by
      change (rename e.symm P).degreeOf x = _
      simpa only [Equiv.symm_apply_apply] using
        degreeOf_rename_of_injective (p := P) e.symm.injective (e x)
    rw [hx]
    exact ha _
  have hf' : ∀ k, Irreducible (ρ (f k)) := fun k => (hirr k).map ρ.toMulEquiv
  have hp' : ρ P = C u * ∏ k, ρ (f k) := by
    rw [hprod, map_mul, map_prod]
    congr 1
    exact MvPolynomial.rename_C _ _
  have hm (Q : MvPolynomial ι K) (b : Bool) :
      Sum.inl b ∈ (ρ Q).vars ↔ (if b then j else i) ∈ Q.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, mem_vars_iff_degreeOf_ne_zero]
    change (rename e.symm Q).degreeOf (Sum.inl b) ≠ 0 ↔ _
    rw [RetainedVariableTransport.degreeOf_rename_retainedEquiv i j hij Q b]
  have h := symbolicDet_ne_zero_iff_same_irreducible_factor (ρ P) ha' u hu
    (fun k => ρ (f k)) hf' hp'
  change symbolicDet (ρ P) ≠ 0 ↔ _
  rw [h]
  simp only [hm, Bool.false_eq_true, ↓reduceIte]

/-- The requisite irreducible factor list actually exists, and the symbolic
minor detects exactly its shared-port relation for every pair of distinct ports. -/
theorem exists_irreducible_factorization_with_minor_criterion [DecidableEq ι]
    (P : MvPolynomial ι K) (hP : P ≠ 0) (ha : MultiaffineFactors.IsMultiaffine P) :
    ∃ (n : ℕ) (u : K) (f : Fin n → MvPolynomial ι K),
      u ≠ 0 ∧ P = C u * ∏ k, f k ∧ (∀ k, Irreducible (f k)) ∧
      (∀ k, MultiaffineFactors.IsMultiaffine (f k)) ∧
      Pairwise (fun k l => Disjoint (f k).vars (f l).vars) ∧
      ∀ i j (hij : i ≠ j),
        symbolicMinor i j hij P ≠ 0 ↔ ∃ k, i ∈ (f k).vars ∧ j ∈ (f k).vars := by
  obtain ⟨n, u, f, hu, hp, hirr, hma, hdis⟩ :=
    MultiaffineFactors.exists_disjoint_irreducible_factorization P hP ha
  exact ⟨n, u, f, hu, hp, hirr, hma, hdis, fun i j hij =>
    symbolicMinor_ne_zero_iff_same_irreducible_factor P ha u hu f hirr hp i j hij⟩

end ArbitraryPorts
end AmplitudeNorm.TensorFactorMinor
