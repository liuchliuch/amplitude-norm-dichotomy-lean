import AmplitudeNorm.ActualSectorPrimitiveCompilers
import AmplitudeNorm.RealProjectiveSource

/-! Real projective density of actual normalized sector maps feeds the physical
resource compiler. The exact same actual map supplies the normalization witness. -/
noncomputable section
namespace AmplitudeNorm.ActualSectorCompilerSource
open scoped MatrixGroups Matrix.Norms.L2Operator
open Matrix PhysicalRestrictionClosure FramedSectorControl DualRailResource

theorem real_primitive_family {G : Library} {n : ℕ}
    (D : DiagonalUnaryFrame) (hD : ∀b, IsAlgebraic ℚ (D.entry b))
    (s : Finset (Bits 6)) [Nonempty s] (e : Option (Fin n) ≃ s)
    (hcover : ∀w, SelectedSectorWords.weight w=3 → w ∈ s)
    (hdense : ∀Q : SpecialLinearGroup (Option (Fin n)) ℝ, Q.toPGL ∈ closure
      (ProjGenLinGroup.mk '' (RealProjectiveSource.realUnits
        (coordinateSource e (framedSectorMatrices G s (sectorFrameUnit D s))) : Set (GL (Option (Fin n)) ℝ))))
    (β : Gadget G 2 0) (c d : ℂ) (hβ : IsOddCap β c d) (hcd : c*d ≠ 0) :
    ∀P : ResourcePrimitives.Primitive,
      LocalCompiler G (ResourcePrimitives.shape P) (ResourcePrimitives.matrix P) β
        (kappa (ResourcePrimitives.shape P) (ResourcePrimitives.matrix P) c d) := by
  let A := coordinateSource e (framedSectorMatrices G s (sectorFrameUnit D s))
  have hA : ∀B ∈ A, ∀i j, IsAlgebraic ℚ (B i j) := by
    intro B hB
    obtain ⟨hu,hi⟩ := sectorFrame_algebraic D hD s
    exact coordinateSource_algebraic e _
      (fun M hM => framedSector_algebraic s _ hu hi hM) hB
  apply real_primitive_compilers (fun j => (e j).val)
    (Subtype.val_injective.comp e.injective) ?_
    (fun j => frameValue D (e j).val) (fun j => frameValue_norm D _)
    (fun j => frameValue_algebraic D hD _) (fun j hj => frameValue_weight_three D _ hj)
    (RealProjectiveSource.realUnits A) ?_ hdense ?_ β c d hβ hcd
  · intro w hw
    exact ⟨e.symm ⟨w,hcover w hw⟩,by simp⟩
  · intro B hB
    exact RealProjectiveSource.realSource_algebraic A hA hB
  · intro B hB
    obtain ⟨M,hM,z,hz,hza,hzM⟩ := hB
    change z • M = (B.val).map Complex.ofReal at hzM
    obtain ⟨T,he⟩ := normalized_source_physical D s e hM
    refine ⟨T,z⁻¹,inv_ne_zero hz,hza.inv,?_⟩
    rw [←hzM,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hz,one_smul]
    exact he

end AmplitudeNorm.ActualSectorCompilerSource
