import AmplitudeNorm.CoherentPencilRecoveryTransport

/-! An original entangling unitary supplies the complete literal nonconstant
symbolic pencil witness. No nonconstant-pencil or nonzero-minor premise remains. -/
noncomputable section
namespace AmplitudeNorm.CoherentPencilRecovery
open MvPolynomial CompactUnary StateTensorPolynomial TensorFactorMinor ChoiInputSpecialization

theorem entangler_has_symbolic_pencil {n : ℕ} (U : QMatrix n)
    (hU : ¬IsProductPreserving U)
    (hl : U.conjTranspose*U=1) (hr : U*U.conjTranspose=1) :
    ∃ i j : Fin n, ∃ k : Fin n, ∃ hij : i ≠ j,
      let v := tripleTensor (choiTensor U) (Sum.inr i) (Sum.inr j) (Sum.inl k)
        (Sum.inr_injective.ne hij) (by simp) (by simp)
      ∃ z w : Bool × Bool, independenceMinor v z w ≠ 0 ∧
        (∀ a ∈ (independenceMinor v z w).support, ∀ p,
          a (p,false)+a (p,true)=2) ∧
        boundaryDet (tensorSlices (ternarySecondThird v)) ≠ 0 ∧
        (∀ a ∈ (boundaryDet (tensorSlices (ternarySecondThird v))).support, ∀ p,
          a (p,false)+a (p,true)=2) := by
  obtain ⟨i,j,k,hij,_,hi,hj⟩ := entangler_two_input_triple U hU hl hr
  refine ⟨i,j,k,hij,?_⟩
  exact triple_symbolic_pencil (choiTensor U) (Sum.inr i) (Sum.inr j) (Sum.inl k)
    (Sum.inr_injective.ne hij) (by simp) (by simp) hi hj

end AmplitudeNorm.CoherentPencilRecovery
