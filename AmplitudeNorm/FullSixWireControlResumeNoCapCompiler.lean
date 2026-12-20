import AmplitudeNorm.FullSixWireControlResumeResource
import AmplitudeNorm.FullSixWireControlCompiler

/-! The complex-control branch no longer needs an exact odd cap as a premise.
A nonsingular actual cap and its algebraic resource dressing suffice. -/
noncomputable section
namespace AmplitudeNorm.FullSixWireControlResume
open FullSixWireControl
open ThreeWireControlExtension PhysicalFlowClosure FramedPhysicalPairing
open ActualSectorCompilerSource DualRailResource PhysicalRestrictionClosure
open scoped MatrixGroups

def bitCoordinates : Option (Fin 63) ≃ Bits 6 := fullCoordinates.trans (fullBitsEquiv 6)

theorem identity_frameValue (w : Bits 6) : frameValue NoncoherentHardness.identityFrame w = 1 := by
  simp [frameValue,NoncoherentHardness.identityFrame,DiagonalUnaryFrame.tensorEntry]

theorem exists_full_rank_cap_complex {G : Library} (h3 : ComplexControl (physicalLie G 3)) :
    ∃ β : Gadget G 2 0, (capMatrix β).det ≠ 0 := by
  apply exists_full_rank_cap NoncoherentHardness.identityFrame
  intro M ht hr
  refine ⟨M,h3 M ht,?_⟩
  ext y x
  simp [frameLieHom,NoncoherentHardness.identityFrame,DiagonalUnaryFrame.conjugate,DiagonalUnaryFrame.tensorEntry]

/-- The actual complex source now compiles all primitive operators using a
full-rank cap, rather than exact odd support of that cap. -/
theorem complex_dressed_primitive_family {G : Library}
    (h3 : ComplexControl (physicalLie G 3))
    (β : Gadget G 2 0) (hβ : (capMatrix β).det ≠ 0) :
    ∀ P : ResourcePrimitives.Primitive,
      LocalCompiler G (ResourcePrimitives.shape P) (ResourcePrimitives.matrix P) β
        (dressedKappa (ResourcePrimitives.shape P) (ResourcePrimitives.matrix P) β) := by
  let D := NoncoherentHardness.identityFrame
  let s := fullSector 6
  let A := coordinateSource fullCoordinates (framedSectorMatrices G s (FramedSectorControl.sectorFrameUnit D s))
  have hA : ∀ B ∈ A, ∀ i j, IsAlgebraic ℚ (B i j) := by
    intro B hB
    obtain ⟨hu,hi⟩ := sectorFrame_algebraic D NoncoherentHardness.identityFrame_algebraic s
    exact coordinateSource_algebraic fullCoordinates _
      (fun M hM => framedSector_algebraic s _ hu hi hM) hB
  have hSL : (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup s ℂ →* GL s ℂ).range ≤
      FramedSectorControl.framedSectorGroup D G s := by
    rw [NoncoherentHardness.identityFrame_group]
    exact complex_SL h3
  have hdense := coordinate_complex_density s (FramedSectorControl.sectorFrameUnit D s) fullCoordinates hSL
  intro P
  apply dressed_complex_local_compiler _ _ (ResourcePrimitives.matrix_ne_zero P)
    (ResourcePrimitives.matrix_algebraic P) bitCoordinates (unitsSource A)
    (fun B hB => hA B.val hB) hdense ?_ β hβ
  intro B hB
  obtain ⟨T,he⟩ := normalized_source_physical D s fullCoordinates hB
  refine ⟨T,1,one_ne_zero,isAlgebraic_one,?_⟩
  have hcoord : (bitCoordinates : Option (Fin 63) → Bits 6) =
      fun j => (fullCoordinates j).val := rfl
  rw [hcoord]
  simpa only [D,identity_frameValue,one_smul] using he

/-- Genuine three-wire complex control alone supplies the complete six-rail
physical compiler; no actual odd-cap assumption remains. -/
theorem compilers_of_complex_three_no_cap {G : Library}
    (h3 : ComplexControl (physicalLie G 3)) : Nonempty (ResourceSimulationGlobal.Compilers G) := by
  obtain ⟨β,hβ⟩ := exists_full_rank_cap_complex h3
  have hlocal := complex_dressed_primitive_family h3 β hβ
  exact ⟨fun P => Classical.choice (ResourcePrimitiveCompiler.exists_dyadic (hlocal P))⟩

theorem sharpP_hard_of_complex_three_no_cap {G : Library}
    (h3 : ComplexControl (physicalLie G 3)) (K : ℝ) (hK : 1<K) :
    TargetStatement.NormRelationSharpPHard G K := by
  obtain ⟨C⟩ := compilers_of_complex_three_no_cap h3
  exact ResourceCountingTransfer.sharpP_hard C K hK

end AmplitudeNorm.FullSixWireControlResume
