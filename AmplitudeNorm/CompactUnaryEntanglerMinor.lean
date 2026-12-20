import AmplitudeNorm.ProductPreserverClassification
import AmplitudeNorm.CompactUnaryRays

/-! Entangling unitaries have a nonzero symbolic two-output minor. This is
proved from the original product-preserver predicate and unitary Choi factor
balance, not assumed as an additional structural input. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open MvPolynomial StateTensorPolynomial ChoiInputSpecialization TensorFactorMinor
open RawProductPreserver LocalProductPolynomial BinaryCoefficients

theorem factors_one_input_one_output_of_minors_zero {n : ℕ} (U : QMatrix n)
    (hzero : ∀ i j : Fin n, ∀ hij : i ≠ j,
      symbolicMinor (Sum.inl i : Fin n ⊕ Fin n) (Sum.inl j) (Sum.inl_injective.ne hij)
        (tensorPolynomial (choiTensor U)) = 0) (hl : U.conjTranspose * U = 1)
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
    apply Subtype.ext
    by_contra hab
    have hminor := (symbolicMinor_ne_zero_iff_same_irreducible_factor _
      (tensorPolynomial_multiaffine _) u hu f hirr hp
      (Sum.inl a.val) (Sum.inl b.val) (Sum.inl_injective.ne hab)).mpr
      ⟨k, a.property, b.property⟩
    exact hminor (hzero a.val b.val hab)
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


theorem paired_factors_of_minors_zero {n : ℕ} (U : QMatrix n)
    (hzero : ∀ i j : Fin n, ∀ hij : i ≠ j,
      symbolicMinor (Sum.inl i : Fin n ⊕ Fin n) (Sum.inl j) (Sum.inl_injective.ne hij)
        (tensorPolynomial (choiTensor U)) = 0) (hl : U.conjTranspose * U = 1)
    (hr : U * U.conjTranspose = 1) :
    ∃ (p : Equiv.Perm (Fin n)) (c : ℂ) (f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ),
      c ≠ 0 ∧ tensorPolynomial (choiTensor U) = C c * ∏ i, f i ∧
      (∀ i, Irreducible (f i)) ∧
      ∀ i, (f i).vars = {Sum.inl (p i), Sum.inr i} := by
  classical
  obtain ⟨m, c, g, hc, hg, hirr, hdis, howns, hpairs⟩ :=
    factors_one_input_one_output_of_minors_zero U hzero hl hr
  choose out hout hout_unique using fun k => (hpairs k).1
  choose inp hinp hinp_unique using fun k => (hpairs k).2
  have houtinj : Function.Injective out := by
    intro k l h
    exact (howns (Sum.inl (out k))).unique (hout k) (by simpa [h] using hout l)
  have hinpinj : Function.Injective inp := by
    intro k l h
    exact (howns (Sum.inr (inp k))).unique (hinp k) (by simpa [h] using hinp l)
  have houtsurj : Function.Surjective out := by
    intro i
    obtain ⟨k, hk, _⟩ := howns (Sum.inl i)
    exact ⟨k, (hout_unique k i hk).symm⟩
  have hinpsurj : Function.Surjective inp := by
    intro i
    obtain ⟨k, hk, _⟩ := howns (Sum.inr i)
    exact ⟨k, (hinp_unique k i hk).symm⟩
  let ei : Fin m ≃ Fin n := Equiv.ofBijective inp ⟨hinpinj, hinpsurj⟩
  let eo : Fin m ≃ Fin n := Equiv.ofBijective out ⟨houtinj, houtsurj⟩
  let p : Equiv.Perm (Fin n) := ei.symm.trans eo
  let f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ := fun i => g (ei.symm i)
  refine ⟨p, c, f, hc, ?_, fun i => hirr (ei.symm i), ?_⟩
  · rw [hg]
    congr 1
    exact (Equiv.prod_comp ei.symm g).symm
  · intro i
    ext port
    cases port with
    | inl o =>
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inl_ne_inr,
        or_false]
      change Sum.inl o ∈ (g (ei.symm i)).vars ↔ o = out (ei.symm i)
      exact ⟨hout_unique _ _, fun h => h ▸ hout (ei.symm i)⟩
    | inr j =>
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Sum.inr_ne_inl,
        false_or]
      have he : inp (ei.symm i) = i := ei.apply_symm_apply i
      change Sum.inr j ∈ (g (ei.symm i)).vars ↔ j = i
      constructor
      · intro h
        exact (hinp_unique (ei.symm i) j h).trans he
      · intro h
        subst j
        simpa only [he] using hinp (ei.symm i)


theorem raw_product_of_minors_zero {n : ℕ} (U : QMatrix n) (hzero : ∀ i j : Fin n, ∀ hij : i ≠ j,
      symbolicMinor (Sum.inl i : Fin n ⊕ Fin n) (Sum.inl j) (Sum.inl_injective.ne hij)
        (tensorPolynomial (choiTensor U)) = 0)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1) :
    ∃ (p : Equiv.Perm (Fin n)) (c : ℂ) (A : Fin n → Matrix Bool Bool ℂ),
      c ≠ 0 ∧ ∀ y x, U y x = c * ∏ i, A i (y (p i)) (x i) := by
  classical
  obtain ⟨p, c, f, hc, hp, hirr, hvars⟩ := paired_factors_of_minors_zero U hzero hl hr
  have hfa : ∀ i, MultiaffineFactors.IsMultiaffine (f i) := by
    apply MultiaffineFactors.factors_multiaffine c hc f (fun i => (hirr i).ne_zero)
    rw [← hp]
    exact tensorPolynomial_multiaffine _
  have hex : ∀ i, ∃ q : MvPolynomial Bool ℂ, rename (pairEmbedding p i) q = f i := by
    intro i
    apply exists_rename_eq_of_vars_subset_range _ _ (pairEmbedding p i).injective
    intro k hk
    rw [hvars i] at hk
    rcases Finset.mem_insert.mp hk with h | h
    · subst k
      exact ⟨false, rfl⟩
    · have h := Finset.mem_singleton.mp h
      subst k
      exact ⟨true, rfl⟩
  choose q hq using hex
  have hqa : ∀ i, MultiaffineFactors.IsMultiaffine (q i) := by
    intro i b
    have hd := degreeOf_rename_of_injective (p := q i) (pairEmbedding p i).injective b
    rw [hq i] at hd
    rw [← hd]
    exact hfa i _
  refine ⟨p, c, fun i => coefficientUnary (q i), hc, ?_⟩
  have he : tensorPolynomial (choiTensor U) =
      tensorPolynomial (choiTensor (localProductMatrix p c (fun i => coefficientUnary (q i)))) := by
    rw [hp, choi_localProduct_polynomial]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [pairPolynomial_of_rename p i (q i) (hqa i), hq i]
  have hv := tensorPolynomial_injective he
  intro y x
  exact congrFun hv (Sum.elim y x)


/-- Vanishing all symbolic two-output minors forces a literal local unitary
permutation, via balanced Choi factors and coefficient reconstruction. -/
theorem local_unitary_permutation_of_minors_zero {n : ℕ} (U : QMatrix n)
    (hzero : ∀ i j : Fin n, ∀ hij : i ≠ j,
      symbolicMinor (Sum.inl i : Fin n ⊕ Fin n) (Sum.inl j) (Sum.inl_injective.ne hij)
        (tensorPolynomial (choiTensor U)) = 0)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1) :
    LocalProductMatrices.IsLocalUnitaryPermutation U := by
  obtain ⟨p, c, A, _, he⟩ := raw_product_of_minors_zero U hzero hl hr
  exact NormalizeLocalProducts.normalize_local_product U p c A he hl

/-- An entangling native unitary necessarily has a symbolic retained pair
whose determinant polynomial is genuinely nonzero. -/
theorem entangler_has_nonzero_output_minor {n : ℕ} (U : QMatrix n)
    (hU : ¬ IsProductPreserving U)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1) :
    ∃ i j : Fin n, ∃ hij : i ≠ j,
      symbolicMinor (Sum.inl i : Fin n ⊕ Fin n) (Sum.inl j) (Sum.inl_injective.ne hij)
        (tensorPolynomial (choiTensor U)) ≠ 0 := by
  by_contra hn
  push Not at hn
  exact hU (LocalProductMatrices.isProductPreserving_of_localUnitaryPermutation
    (local_unitary_permutation_of_minors_zero U hn hl hr))

end AmplitudeNorm.CompactUnary
