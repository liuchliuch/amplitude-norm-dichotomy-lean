import AmplitudeNorm.CoherentReversiblePencilRecoveryDegrees
import AmplitudeNorm.CoherentPencilRecoveryOrdered

/-! Original filter, coherence and native entanglement choose actual fixed
input preparations while retaining every output and one input symbolically. -/
noncomputable section
namespace AmplitudeNorm.CoherentReversiblePencilRecovery
open MvPolynomial CompactUnary CoherentPencilRecovery CoherentMeasurementRecovery

 theorem entangler_actual_input_selection {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    {n : ℕ} (U : QMatrix n) (hU : ¬IsProductPreserving U)
    (hl : U.conjTranspose*U=1) (hr : U*U.conjTranspose=1) :
    ∃ m : ℕ, ∃ I O : Fin (m+2) ≃ Fin n, ∃ z w : Bool × Bool,
    ∃ E : Fin m → ℂ × ℂ,
      (∀ i, E i ∈ canonicalPreparationRays G) ∧
      (∀ i, ProjectiveGrid.NonzeroRay (E i)) ∧
      (∀ i, pairState (E i) ∈ CoherentControl.rectangularClosure G 0 1) ∧
      let v := orderedPencilTensor U I O
      let P := specializeBoundaries m (rename (witnessCoordinates m) (independenceMinor v z w)) E
      let D := specializeBoundaries m (rename (pencilCoordinates m)
        (boundaryDet (tensorSlices (ternarySecondThird v)))) E
      P ≠ 0 ∧ D ≠ 0 ∧ BoundaryHomogeneous (m+1) P (fun _ => 2) ∧
      (∀ a ∈ P.support, a (baseVariable (m+1) false)+a (baseVariable (m+1) true)=0) ∧
      BoundaryHomogeneous (m+1) D (fun _ => 2) ∧
      (∀ a ∈ D.support, a (baseVariable (m+1) false)+a (baseVariable (m+1) true)=2) := by
  obtain ⟨m,I,O,z,w,hW,hWh,hD,hDh⟩ := entangler_ordered_symbolic_pencil U hU hl hr
  obtain ⟨E,hE,hnz,hprep,hPE,hDE⟩ := select_ordered_pencil_inputs hfilter hcoh m _ _ hW hD hWh hDh
  obtain ⟨hpout,hpfree⟩ := specialized_witness_degrees m _ hWh E
  obtain ⟨hdout,hdfree⟩ := specialized_determinant_degrees m _ hDh E
  exact ⟨m,I,O,z,w,E,hE,hnz,hprep,hPE,hDE,hpout,hpfree,hdout,hdfree⟩

end AmplitudeNorm.CoherentReversiblePencilRecovery
