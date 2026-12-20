import AmplitudeNorm.TensorFactorMinor
import AmplitudeNorm.ChoiInputSpecialization
import AmplitudeNorm.ChoiTensorFactors

namespace AmplitudeNorm.SymbolicMinorSpecialization
open MvPolynomial BinaryCoefficients TensorFactorMinor ChoiInputSpecialization
open Classical
variable {K ι : Type*} [Field K]

/-- Retain two literal variables and substitute constants for every other one. -/
noncomputable def keepTwo (i j : ι) (z : ι → K) : MvPolynomial ι K →+* MvPolynomial Bool K :=
  eval₂Hom C (fun k => if k = i then X false else if k = j then X true else C (z k))

@[simp] theorem keepTwo_C (i j : ι) (z : ι → K) (c : K) : keepTwo i j z (C c) = C c := by
  simp [keepTwo]

@[simp] theorem keepTwo_X (i j k : ι) (z : ι → K) :
    keepTwo i j z (X k) = if k = i then X false else if k = j then X true else C (z k) := by
  simp [keepTwo]

/-- Exact connection between literal substitution and the symbolic minor
polynomial in the other original variables. -/
theorem polynomialDet_keepTwo (i j : ι) (hij : i ≠ j) (z : ι → K)
    (P : MvPolynomial ι K) :
    polynomialDet (keepTwo i j z P) =
      eval (fun k : {x : ι // x ≠ i ∧ x ≠ j} => z k.val) (symbolicMinor i j hij P) := by
  let e := RetainedVariableTransport.retainedEquiv i j hij
  let φ := eval (fun k : {x : ι // x ≠ i ∧ x ≠ j} => z k.val)
  let ψ := (MvPolynomial.map φ).comp
    ((sumAlgEquiv K Bool {x : ι // x ≠ i ∧ x ≠ j}).toRingEquiv.toRingHom.comp
      (rename e.symm).toRingHom)
  have he : keepTwo i j z = ψ := by
    ext k
    · simp [ψ, keepTwo, φ]
    · by_cases hki : k = i
      · subst k
        have hx : e.symm i = Sum.inl false := e.symm_apply_eq.mpr rfl
        simp [ψ, keepTwo, hx]
      · by_cases hkj : k = j
        · subst k
          have hx : e.symm j = Sum.inl true := e.symm_apply_eq.mpr rfl
          simp [ψ, keepTwo, hx, Ne.symm hij]
        · have hx : e.symm k = Sum.inr ⟨k, hki, hkj⟩ := by
            simp [e, RetainedVariableTransport.retainedEquiv, hki, hkj]
          simp [ψ, keepTwo, hx, hki, hkj, φ]
  rw [he]
  exact polynomialDet_map φ _

/-- Exact substitution through the physical input-specialization map. -/
theorem keepTwo_inputSpecialization {I O : Type*} (i j : O)
    (z : O ⊕ I → K) (P : MvPolynomial (O ⊕ I) K) :
    keepTwo (Sum.inl i) (Sum.inl j) z P =
      keepTwo i j (z ∘ Sum.inl) (inputSpecialization (z ∘ Sum.inr) P) := by
  have he : keepTwo (Sum.inl i) (Sum.inl j) z =
      (keepTwo i j (z ∘ Sum.inl)).comp (inputSpecialization (z ∘ Sum.inr)) := by
    ext k
    · simp [inputSpecialization]
    · cases k with
      | inl k => simp [inputSpecialization, keepTwo]
      | inr k => simp [inputSpecialization, keepTwo]
  exact DFunLike.congr_fun he P

/-- A product of output unaries has zero determinant after keeping any two
distinct outputs and substituting arbitrary other boundary values. -/
theorem polynomialDet_keepTwo_product [Fintype ι] (i j : ι) (hij : i ≠ j)
    (z : ι → K) (c : K) (f : ι → Bool → K) :
    polynomialDet (keepTwo i j z (C c * ∏ k, (C (f k false) + C (f k true) * X k))) = 0 := by
  classical
  let g : ι → MvPolynomial ι K := fun k => C (f k false) + C (f k true) * X k
  have hj : j ∈ Finset.univ.erase i := by simp [Ne.symm hij]
  have hp : (∏ k, g k) = g i * (g j * ∏ k ∈ (Finset.univ.erase i).erase j, g k) := by
    rw [Finset.mul_prod_erase _ _ hj, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  let r : K := ∏ k ∈ (Finset.univ.erase i).erase j, (f k false + f k true * z k)
  have hr : keepTwo i j z (∏ k ∈ (Finset.univ.erase i).erase j, g k) = C r := by
    simp only [map_prod, r]
    apply Finset.prod_congr rfl
    intro k hk
    have hkj := (Finset.mem_erase.mp hk).1
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [g, hki, hkj]
  have he : keepTwo i j z (C c * ∏ k, g k) =
      C (c * r) * (FactorMinor.unaryAffine false (f i false) (f i true) *
        FactorMinor.unaryAffine true (f j false) (f j true)) := by
    rw [hp, map_mul, map_mul, map_mul, hr]
    simp only [keepTwo_C, g, map_add, map_mul, keepTwo_X, ↓reduceIte,
      Ne.symm hij, FactorMinor.unaryAffine, map_mul]
    ring
  change polynomialDet (keepTwo i j z (C c * ∏ k, g k)) = 0
  rw [he, polynomialDet_C_mul, FactorMinor.unaryAffine_mul, polynomialDet_bilinear]
  ring

/-- The actual normalized-product-preservation predicate forces every
symbolic two-output minor of the actual Choi tensor to vanish identically. -/
theorem product_preserver_output_minor_zero {n : ℕ} (U : QMatrix n)
    (hU : IsProductPreserving U) (i j : Fin n) (hij : i ≠ j) :
    symbolicMinor (Sum.inl i : Fin n ⊕ Fin n) (Sum.inl j) (Sum.inl_injective.ne hij)
      (StateTensorPolynomial.tensorPolynomial (choiTensor U)) = 0 := by
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  let z : Fin n ⊕ Fin n → ℂ := fun p =>
    if hp : p ≠ Sum.inl i ∧ p ≠ Sum.inl j then x ⟨p, hp⟩ else 0
  have hz : (fun k : {p : Fin n ⊕ Fin n // p ≠ Sum.inl i ∧ p ≠ Sum.inl j} => z k.val) = x := by
    funext k
    simp [z, k.property]
  rw [← hz, ← polynomialDet_keepTwo, keepTwo_inputSpecialization]
  obtain ⟨c, f, hf⟩ := product_preserver_specializations U hU (z ∘ Sum.inr)
  rw [hf]
  exact polynomialDet_keepTwo_product i j hij (z ∘ Sum.inl) c f

/-- Therefore no irreducible Choi factor of an actual product-preserving gate
contains two different output ports. This is derived from the physical
predicate, rather than postulated as a tensor property. -/
theorem product_preserver_factor_outputs_unique {n : ℕ} (U : QMatrix n)
    (hU : IsProductPreserving U) {J : Type*} [Fintype J]
    (u : ℂ) (hu : u ≠ 0) (f : J → MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (hirr : ∀ k, Irreducible (f k))
    (hp : StateTensorPolynomial.tensorPolynomial (choiTensor U) = C u * ∏ k, f k)
    (k : J) (i j : Fin n) (hi : Sum.inl i ∈ (f k).vars) (hj : Sum.inl j ∈ (f k).vars) : i = j := by
  by_contra hij
  have hn := (symbolicMinor_ne_zero_iff_same_irreducible_factor _
    (StateTensorPolynomial.tensorPolynomial_multiaffine _) u hu f hirr hp
    (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij)).mpr ⟨k, hi, hj⟩
  exact hn (product_preserver_output_minor_zero U hU i j hij)

/-- A product-preserving unitary has actual irreducible Choi factors with
exactly one original output and exactly one original input each. -/
theorem product_preserver_factors_one_input_one_output {n : ℕ} (U : QMatrix n)
    (hU : IsProductPreserving U) (hl : U.conjTranspose * U = 1)
    (hr : U * U.conjTranspose = 1) :
    ∃ (m : ℕ) (u : ℂ) (f : Fin m → MvPolynomial (Fin n ⊕ Fin n) ℂ),
      u ≠ 0 ∧ StateTensorPolynomial.tensorPolynomial (choiTensor U) = C u * ∏ k, f k ∧
      (∀ k, Irreducible (f k)) ∧
      Pairwise (fun k l => Disjoint (f k).vars (f l).vars) ∧
      (∀ p : Fin n ⊕ Fin n, ∃! k, p ∈ (f k).vars) ∧
      ∀ k, (∃! i : Fin n, Sum.inl i ∈ (f k).vars) ∧
        (∃! j : Fin n, Sum.inr j ∈ (f k).vars) := by
  classical
  have hmat : ChoiTensorFactors.tensorMatrix (choiTensor U) = U.transpose := rfl
  have hleft : U.transpose.conjTranspose * U.transpose = 1 := by
    have h := congrArg Matrix.transpose hr
    simpa only [Matrix.transpose_mul, Matrix.transpose_conjTranspose, Matrix.conjTranspose_transpose, Matrix.transpose_one] using h
  have hright : U.transpose * U.transpose.conjTranspose = 1 := by
    have h := congrArg Matrix.transpose hl
    simpa only [Matrix.transpose_mul, Matrix.transpose_conjTranspose, Matrix.conjTranspose_transpose, Matrix.transpose_one] using h
  rw [← hmat] at hleft hright
  obtain ⟨m, u, f, hu, hp, hirr, hdis, hfact, hbal, howns⟩ :=
    ChoiTensorFactors.exists_balanced_irreducible_choi_factors (choiTensor U) hleft hright
  refine ⟨m, u, f, hu, hp, hirr, hdis, howns, ?_⟩
  intro k
  let A := ChoiTensorFactors.InputPart (fun p => p ∈ (f k).vars)
  let B := ChoiTensorFactors.OutputPart (fun p => p ∈ (f k).vars)
  have hA : Subsingleton A := by
    constructor
    intro a b
    exact Subtype.ext (product_preserver_factor_outputs_unique U hU u hu f hirr hp k
      a.val b.val a.property b.property)
  have hAle : Fintype.card A ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => hA.elim a b)
  have hBle : Fintype.card B ≤ 1 := (hbal k).trans_le hAle
  have hB : Subsingleton B := ⟨Fintype.card_le_one_iff.mp hBle⟩
  have hAn : Nonempty A := by
    obtain ⟨p, hp'⟩ := MultiaffineFactors.irreducible_vars_nonempty (f k) (hirr k)
    cases p with
    | inl i => exact ⟨⟨i, hp'⟩⟩
    | inr j =>
      have hBp : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨⟨j, hp'⟩⟩
      rw [hbal k] at hBp
      exact Fintype.card_pos_iff.mp hBp
  have hBn : Nonempty B := by
    apply Fintype.card_pos_iff.mp
    rw [hbal k]
    exact Fintype.card_pos_iff.mpr hAn
  obtain ⟨i, hi⟩ := hAn
  obtain ⟨j, hj⟩ := hBn
  constructor
  · exact ⟨i, hi, fun i' hi' => congrArg Subtype.val (hA.elim ⟨i', hi'⟩ ⟨i, hi⟩)⟩
  · exact ⟨j, hj, fun j' hj' => congrArg Subtype.val (hB.elim ⟨j', hj'⟩ ⟨j, hj⟩)⟩

end AmplitudeNorm.SymbolicMinorSpecialization
