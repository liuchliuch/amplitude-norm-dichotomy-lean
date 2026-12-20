import AmplitudeNorm.CompactUnaryEntanglerMinor

/-! A native entangler has two output ports and one input port in one
irreducible Choi factor. Thus two symbolic minor witnesses share the retained
input. No extra nonconstant-pencil or realizability hypothesis is assumed. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open MvPolynomial StateTensorPolynomial ChoiInputSpecialization TensorFactorMinor

/-- Two distinct output ports in an entangling unitary's irreducible Choi
factor can be joined to an input port in that same factor. -/
theorem entangler_has_connected_triple {n : ℕ} (U : QMatrix n)
    (hU : ¬ IsProductPreserving U)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1) :
    ∃ i j : Fin n, ∃ k : Fin n, ∃ hij : i ≠ j,
      symbolicMinor (Sum.inl i : Fin n ⊕ Fin n) (Sum.inl j) (Sum.inl_injective.ne hij)
        (tensorPolynomial (choiTensor U)) ≠ 0 ∧
      symbolicMinor (Sum.inl i : Fin n ⊕ Fin n) (Sum.inr k) (by simp)
        (tensorPolynomial (choiTensor U)) ≠ 0 ∧
      symbolicMinor (Sum.inl j : Fin n ⊕ Fin n) (Sum.inr k) (by simp)
        (tensorPolynomial (choiTensor U)) ≠ 0 := by
  classical
  obtain ⟨i,j,hij,hminor⟩ := entangler_has_nonzero_output_minor U hU hl hr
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
  obtain ⟨m,u,f,hu,hp,hirr,_,_,hbal,_⟩ :=
    ChoiTensorFactors.exists_balanced_irreducible_choi_factors (choiTensor U) hleft hright
  obtain ⟨l,hil,hjl⟩ :=
    (symbolicMinor_ne_zero_iff_same_irreducible_factor _
      (tensorPolynomial_multiaffine _) u hu f hirr hp
      (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij)).mp hminor
  have hAn : Nonempty (ChoiTensorFactors.InputPart (fun p => p ∈ (f l).vars)) :=
    ⟨⟨i,hil⟩⟩
  have hBn : Nonempty (ChoiTensorFactors.OutputPart (fun p => p ∈ (f l).vars)) := by
    apply Fintype.card_pos_iff.mp
    rw [hbal l]
    exact Fintype.card_pos_iff.mpr hAn
  obtain ⟨k,hkl⟩ := hBn
  refine ⟨i,j,k,hij,hminor,?_,?_⟩
  · exact (symbolicMinor_ne_zero_iff_same_irreducible_factor _
      (tensorPolynomial_multiaffine _) u hu f hirr hp
      (Sum.inl i) (Sum.inr k) (by simp)).mpr ⟨l,hil,hkl⟩
  · exact (symbolicMinor_ne_zero_iff_same_irreducible_factor _
      (tensorPolynomial_multiaffine _) u hu f hirr hp
      (Sum.inl j) (Sum.inr k) (by simp)).mpr ⟨l,hjl,hkl⟩

end AmplitudeNorm.CompactUnary
