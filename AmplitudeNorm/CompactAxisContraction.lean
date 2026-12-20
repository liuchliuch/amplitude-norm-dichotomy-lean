import AmplitudeNorm.CompactAxisGrid

/-! The invertible native-tensor end of monomial contraction rigidity.
Balanced irreducible Choi factors plus fixed retained-pair support force each
factor to have one input and one output. -/
noncomputable section
namespace AmplitudeNorm.CompactAxis
open MvPolynomial StateTensorPolynomial ChoiInputSpecialization TensorFactorMinor

/-- One fixed parity relation on the support of a retained input-output pair. -/
def FixedPairParity {n : ℕ} (U : QMatrix n) (i j : Fin n) : Prop :=
  (∀ y x, U y x ≠ 0 → y i = x j) ∨ (∀ y x, U y x ≠ 0 → y i ≠ x j)

theorem unitary_column_nonzero {n : ℕ} (U : QMatrix n)
    (hU : U.conjTranspose * U = 1) (x : Bits n) : ∃ y, U y x ≠ 0 := by
  by_contra h
  push Not at h
  have he := congrArg (fun M : QMatrix n => M x x) hU
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at he

/-- A unitary column cannot enforce two fixed input parities through the same
output: one of its input bit strings would otherwise have an identically zero column. -/
theorem fixedPairParity_unique_input {n : ℕ} (U : QMatrix n)
    (hU : U.conjTranspose * U = 1) (i j k : Fin n)
    (hj : FixedPairParity U i j) (hk : FixedPairParity U i k) : j = k := by
  classical
  by_contra hjk
  let x : Bits n := Function.update (fun _ => false) k true
  have hxj : x j = false := by simp [x, Function.update_of_ne hjk]
  have hxk : x k = true := by simp [x]
  obtain ⟨y,hy⟩ := unitary_column_nonzero U hU x
  obtain ⟨z,hz⟩ := unitary_column_nonzero U hU (fun _ => false)
  rcases hj with hj | hj <;> rcases hk with hk | hk
  · have h₁ := hj y x hy
    have h₂ := hk y x hy
    simp [hxj,hxk] at h₁ h₂
    exact Bool.false_ne_true (h₁.symm.trans h₂)
  · exact hk z (fun _ => false) hz (hj z (fun _ => false) hz)
  · exact hj z (fun _ => false) hz (hk z (fun _ => false) hz)
  · have h₁ := hj y x hy
    have h₂ := hk y x hy
    rw [hxj] at h₁
    rw [hxk] at h₂
    cases he : y i <;> simp_all

/-- The native-unitary conclusion of monomial contraction rigidity, using
only the fixed support pattern already extracted from each nonzero mixed
symbolic minor. The factorization and product-permutation are derived. -/
theorem local_unitary_permutation_of_mixed_parities {n : ℕ} (U : QMatrix n)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1)
    (hpar : ∀ i j : Fin n,
      symbolicMinor (Sum.inl i : Fin n ⊕ Fin n) (Sum.inr j) (Sum.inl_ne_inr)
        (tensorPolynomial (choiTensor U)) ≠ 0 → FixedPairParity U i j) :
    LocalProductMatrices.IsLocalUnitaryPermutation U := by
  classical
  have hmat : ChoiTensorFactors.tensorMatrix (choiTensor U) = U.transpose := rfl
  have hleft : U.transpose.conjTranspose * U.transpose = 1 := by
    have h := congrArg Matrix.transpose hr
    simpa only [Matrix.transpose_mul, Matrix.transpose_conjTranspose,
      Matrix.conjTranspose_transpose, Matrix.transpose_one] using h
  have hright : U.transpose * U.transpose.conjTranspose = 1 := by
    have h := congrArg Matrix.transpose hl
    simpa only [Matrix.transpose_mul, Matrix.transpose_conjTranspose,
      Matrix.conjTranspose_transpose, Matrix.transpose_one] using h
  rw [← hmat] at hleft hright
  obtain ⟨m,u,f,hu,hp,hirr,hdis,hfact,hbal,howns⟩ :=
    ChoiTensorFactors.exists_balanced_irreducible_choi_factors (choiTensor U) hleft hright
  have hsmall (k : Fin m) :
      Subsingleton (ChoiTensorFactors.InputPart (fun p => p ∈ (f k).vars)) := by
    let A := ChoiTensorFactors.InputPart (fun p => p ∈ (f k).vars)
    let B := ChoiTensorFactors.OutputPart (fun p => p ∈ (f k).vars)
    have hB : Subsingleton B := by
      constructor
      intro a b
      apply Subtype.ext
      have hBn : Nonempty B := ⟨a⟩
      have hAn : Nonempty A := by
        apply Fintype.card_pos_iff.mp
        rw [← hbal k]
        exact Fintype.card_pos_iff.mpr hBn
      obtain ⟨o,ho⟩ := hAn
      have hma : symbolicMinor (Sum.inl o : Fin n ⊕ Fin n) (Sum.inr a.val) Sum.inl_ne_inr
          (tensorPolynomial (choiTensor U)) ≠ 0 :=
        (symbolicMinor_ne_zero_iff_same_irreducible_factor _
          (tensorPolynomial_multiaffine _) u hu f hirr hp _ _ _).mpr ⟨k,ho,a.property⟩
      have hmb : symbolicMinor (Sum.inl o : Fin n ⊕ Fin n) (Sum.inr b.val) Sum.inl_ne_inr
          (tensorPolynomial (choiTensor U)) ≠ 0 :=
        (symbolicMinor_ne_zero_iff_same_irreducible_factor _
          (tensorPolynomial_multiaffine _) u hu f hirr hp _ _ _).mpr ⟨k,ho,b.property⟩
      exact fixedPairParity_unique_input U hl o a.val b.val (hpar _ _ hma) (hpar _ _ hmb)
    have hBle : Fintype.card B ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => hB.elim a b)
    have hAle : Fintype.card A ≤ 1 := (hbal k).symm.trans_le hBle
    exact ⟨Fintype.card_le_one_iff.mp hAle⟩
  apply CompactUnary.local_unitary_permutation_of_minors_zero U _ hl hr
  intro i j hij
  by_contra hn
  obtain ⟨k,hki,hkj⟩ :=
    (symbolicMinor_ne_zero_iff_same_irreducible_factor _
      (tensorPolynomial_multiaffine _) u hu f hirr hp _ _ _).mp hn
  exact hij (congrArg Subtype.val ((hsmall k).elim ⟨i,hki⟩ ⟨j,hkj⟩))

end AmplitudeNorm.CompactAxis
