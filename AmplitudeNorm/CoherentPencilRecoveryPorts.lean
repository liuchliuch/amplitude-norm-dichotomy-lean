import AmplitudeNorm.CompactUnaryTernaryMinor

/-! A balanced entangling Choi factor has two input ports and an output port.
All pair minors in this triple are genuine nonzero symbolic polynomials. -/
noncomputable section
namespace AmplitudeNorm.CoherentPencilRecovery
open MvPolynomial StateTensorPolynomial ChoiInputSpecialization TensorFactorMinor

theorem entangler_two_input_triple {n : ℕ} (U : QMatrix n)
    (hU : ¬ IsProductPreserving U)
    (hl : U.conjTranspose*U=1) (hr : U*U.conjTranspose=1) :
    ∃ i j : Fin n, ∃ k : Fin n, ∃ hij : i ≠ j,
      symbolicMinor (Sum.inr i : Fin n ⊕ Fin n) (Sum.inr j) (Sum.inr_injective.ne hij)
        (tensorPolynomial (choiTensor U)) ≠ 0 ∧
      symbolicMinor (Sum.inr i : Fin n ⊕ Fin n) (Sum.inl k) (by simp)
        (tensorPolynomial (choiTensor U)) ≠ 0 ∧
      symbolicMinor (Sum.inr j : Fin n ⊕ Fin n) (Sum.inl k) (by simp)
        (tensorPolynomial (choiTensor U)) ≠ 0 := by
  classical
  obtain ⟨o,p,hop,hminor⟩ := CompactUnary.entangler_has_nonzero_output_minor U hU hl hr
  have hmat : ChoiTensorFactors.tensorMatrix (choiTensor U)=U.transpose := rfl
  have hleft : U.transpose.conjTranspose*U.transpose=1 := by
    have he := congrArg Matrix.transpose hr
    simpa only [Matrix.transpose_mul,Matrix.transpose_conjTranspose,
      Matrix.conjTranspose_transpose,Matrix.transpose_one] using he
  have hright : U.transpose*U.transpose.conjTranspose=1 := by
    have he := congrArg Matrix.transpose hl
    simpa only [Matrix.transpose_mul,Matrix.transpose_conjTranspose,
      Matrix.conjTranspose_transpose,Matrix.transpose_one] using he
  rw [←hmat] at hleft hright
  obtain ⟨m,c,f,hc,hf,hirr,_,_,hbal,_⟩ :=
    ChoiTensorFactors.exists_balanced_irreducible_choi_factors (choiTensor U) hleft hright
  obtain ⟨l,hol,hpl⟩ :=
    (symbolicMinor_ne_zero_iff_same_irreducible_factor _
      (tensorPolynomial_multiaffine _) c hc f hirr hf
      (Sum.inl o) (Sum.inl p) (Sum.inl_injective.ne hop)).mp hminor
  let A := ChoiTensorFactors.InputPart (fun q => q ∈ (f l).vars)
  let B := ChoiTensorFactors.OutputPart (fun q => q ∈ (f l).vars)
  have hA : 1<Fintype.card A := by
    apply Fintype.one_lt_card_iff.mpr
    refine ⟨⟨o,hol⟩,⟨p,hpl⟩,?_⟩
    intro he
    exact hop (congrArg Subtype.val he)
  have hB : 1<Fintype.card B := by rw [hbal l]; exact hA
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp hB
  have hneq : i.val ≠ j.val := fun he => hij (Subtype.ext he)
  refine ⟨i.val,j.val,o,hneq,?_,?_,?_⟩
  · exact (symbolicMinor_ne_zero_iff_same_irreducible_factor _
      (tensorPolynomial_multiaffine _) c hc f hirr hf
      (Sum.inr i.val) (Sum.inr j.val) (Sum.inr_injective.ne hneq)).mpr
      ⟨l,i.property,j.property⟩
  · exact (symbolicMinor_ne_zero_iff_same_irreducible_factor _
      (tensorPolynomial_multiaffine _) c hc f hirr hf
      (Sum.inr i.val) (Sum.inl o) (by simp)).mpr ⟨l,i.property,hol⟩
  · exact (symbolicMinor_ne_zero_iff_same_irreducible_factor _
      (tensorPolynomial_multiaffine _) c hc f hirr hf
      (Sum.inr j.val) (Sum.inl o) (by simp)).mpr ⟨l,j.property,hol⟩

end AmplitudeNorm.CoherentPencilRecovery
