import AmplitudeNorm.CoherentReversiblePencilRecoveryRenaming
import AmplitudeNorm.CoherentMeasurementRecoveryCircuitCoordinates

/-! Concrete input-first coordinates for an ordered native pencil. -/
noncomputable section
namespace AmplitudeNorm.CoherentReversiblePencilRecovery
open MvPolynomial CoherentMeasurementRecovery

 def pencilFlatCoordinates (m : ℕ) :
    (Unit ⊕ (Fin (m+1) ⊕ Fin m)) × Bool ≃
      (Fin m × Bool) ⊕ ((Fin (m+1) × Bool) ⊕ Bool) where
  toFun
    | (.inl _,b) => .inr (.inr b)
    | (.inr (.inl i),b) => .inr (.inl (i,b))
    | (.inr (.inr i),b) => .inl (i,b)
  invFun
    | .inl (i,b) => (.inr (.inr i),b)
    | .inr (.inl (i,b)) => (.inr (.inl i),b)
    | .inr (.inr b) => (.inl (),b)
  left_inv p := by rcases p with ⟨u | (i | i),b⟩; cases u <;> rfl; rfl; rfl
  right_inv p := by rcases p with ⟨i,b⟩ | (⟨i,b⟩ | b) <;> rfl

 def pencilCoordinates (m : ℕ) :
    (Unit ⊕ (Fin (m+1) ⊕ Fin m)) × Bool ≃
      BoundaryVariables (BoundaryVariables Bool (m+1)) m :=
  (pencilFlatCoordinates m).trans
    ((Equiv.sumCongr (Equiv.refl _) (boundaryCoordinates Bool (m+1)).symm).trans
      (boundaryCoordinates (BoundaryVariables Bool (m+1)) m).symm)

 def witnessCoordinates (m : ℕ) (p : (Fin (m+1) ⊕ Fin m) × Bool) :
    BoundaryVariables (BoundaryVariables Bool (m+1)) m :=
  pencilCoordinates m (.inr p.1,p.2)

 theorem witnessCoordinates_injective (m : ℕ) : Function.Injective (witnessCoordinates m) := by
  intro p q he
  have hh := (pencilCoordinates m).injective he
  have hc := Prod.mk.inj hh
  exact Prod.ext (Sum.inr.inj hc.1) hc.2

 @[simp] theorem pencilCoordinates_input (m : ℕ) (i : Fin m) (b : Bool) :
    pencilCoordinates m (.inr (.inr i),b) = boundaryVariable m i b := rfl
 @[simp] theorem pencilCoordinates_output (m : ℕ) (i : Fin (m+1)) (b : Bool) :
    pencilCoordinates m (.inr (.inl i),b) = baseVariable m (boundaryVariable (m+1) i b) := rfl
 @[simp] theorem pencilCoordinates_free (m : ℕ) (b : Bool) :
    pencilCoordinates m (.inl (),b) = baseVariable m (baseVariable (m+1) b) := rfl
 @[simp] theorem witnessCoordinates_input (m : ℕ) (i : Fin m) (b : Bool) :
    witnessCoordinates m (.inr i,b) = boundaryVariable m i b := rfl
 @[simp] theorem witnessCoordinates_output (m : ℕ) (i : Fin (m+1)) (b : Bool) :
    witnessCoordinates m (.inl i,b) = baseVariable m (boundaryVariable (m+1) i b) := rfl

 theorem select_ordered_pencil_inputs {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence) (m : ℕ)
    (W : MvPolynomial ((Fin (m+1) ⊕ Fin m) × Bool) ℂ)
    (D : MvPolynomial ((Unit ⊕ (Fin (m+1) ⊕ Fin m)) × Bool) ℂ)
    (hW : W ≠ 0) (hD : D ≠ 0)
    (hWh : ∀ a ∈ W.support, ∀ i, a (i,false)+a (i,true)=2)
    (hDh : ∀ a ∈ D.support, ∀ i, a (i,false)+a (i,true)=2) :
    ∃ E : Fin m → ℂ × ℂ,
      (∀ i, E i ∈ canonicalPreparationRays G) ∧
      (∀ i, ProjectiveGrid.NonzeroRay (E i)) ∧
      (∀ i, pairState (E i) ∈ CoherentControl.rectangularClosure G 0 1) ∧
      specializeBoundaries m (rename (witnessCoordinates m) W) E ≠ 0 ∧
      specializeBoundaries m (rename (pencilCoordinates m) D) E ≠ 0 := by
  apply select_original_joint_witness hfilter hcoh m _ _ (fun _ => 2) (fun _ => 2)
  · exact boundaryHomogeneous_rename m _ (witnessCoordinates_injective m)
      (fun i b => (.inr i,b)) (fun _ _ => rfl) W _ (fun a ha i => hWh a ha (.inr i))
  · exact boundaryHomogeneous_rename m _ (pencilCoordinates m).injective
      (fun i b => (.inr (.inr i),b)) (fun _ _ => rfl) D _ (fun a ha i => hDh a ha (.inr (.inr i)))
  · exact fun he => hW ((rename_injective _ (witnessCoordinates_injective m)) (by simpa using he))
  · exact fun he => hD ((rename_injective _ (pencilCoordinates m).injective) (by simpa using he))

end AmplitudeNorm.CoherentReversiblePencilRecovery
