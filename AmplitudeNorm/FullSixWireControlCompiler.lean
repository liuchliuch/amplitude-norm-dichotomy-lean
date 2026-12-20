import AmplitudeNorm.FullSixWireControl
import AmplitudeNorm.NoncoherentHardness

/-! The existing six-rail physical compiler consumes the genuinely extended
full-six-wire SL group. The three-wire premise and the cap remain explicit. -/
noncomputable section
namespace AmplitudeNorm.FullSixWireControl
open ThreeWireControlExtension PhysicalFlowClosure FramedPhysicalPairing
open ActualSectorCompilerSource DualRailResource PhysicalRestrictionClosure

noncomputable def fullBitsEquiv (n : ℕ) : FullVertex n ≃ Bits n where
  toFun := Subtype.val
  invFun := fun x => ⟨x,Finset.mem_univ _⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem card_full_six : Fintype.card (FullVertex 6) = 64 := by
  rw [Fintype.card_congr (fullBitsEquiv 6)]
  decide

noncomputable def fullCoordinates : Option (Fin 63) ≃ FullVertex 6 :=
  Fintype.equivOfCardEq (by rw [card_full_six]; simp)

/-- Classification of the actual closed group, not a false assumption that the
complex approximants are real, supplies the appropriate real or complex compiler. -/
theorem compilers_of_real_three {G : Library}
    (D : DiagonalUnaryFrame) (hD : ∀ b, IsAlgebraic ℚ (D.entry b))
    (h3 : RealControl (framedLie D G 3))
    (β : Gadget G 2 0) (c d : ℂ) (hβ : IsOddCap β c d) (hcd : c*d ≠ 0) :
    Nonempty (ResourceSimulationGlobal.Compilers G) := by
  apply NoncoherentHardness.compilers_of_real_sector D hD (fullSector 6)
    (by rw [card_full_six]; omega) fullCoordinates
    (fun w _ => Finset.mem_univ w) (real_SL D h3) β c d hβ hcd

/-- Complex full control uses the complex physical compiler directly. -/
theorem compilers_of_complex_three {G : Library}
    (h3 : ComplexControl (physicalLie G 3))
    (β : Gadget G 2 0) (c d : ℂ) (hβ : IsOddCap β c d) (hcd : c*d ≠ 0) :
    Nonempty (ResourceSimulationGlobal.Compilers G) := by
  have hSL : (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (FullVertex 6) ℂ →*
      (Matrix (FullVertex 6) (FullVertex 6) ℂ)ˣ).range ≤
      FramedSectorControl.framedSectorGroup NoncoherentHardness.identityFrame G (fullSector 6) := by
    rw [NoncoherentHardness.identityFrame_group]
    exact complex_SL h3
  have hlocal := complex_primitive_family NoncoherentHardness.identityFrame
    NoncoherentHardness.identityFrame_algebraic (fullSector 6) fullCoordinates
    (fun w _ => Finset.mem_univ w) hSL β c d hβ hcd
  exact ⟨fun P => Classical.choice (ResourcePrimitiveCompiler.exists_dyadic (hlocal P))⟩

/-- Conditional on genuine three-wire control and the literal cap, the extension
now reaches the already-proved unrestricted-zero relation-oracle hardness theorem. -/
theorem sharpP_hard_of_real_three {G : Library}
    (D : DiagonalUnaryFrame) (hD : ∀ b, IsAlgebraic ℚ (D.entry b))
    (h3 : RealControl (framedLie D G 3))
    (β : Gadget G 2 0) (c d : ℂ) (hβ : IsOddCap β c d) (hcd : c*d ≠ 0)
    (K : ℝ) (hK : 1<K) : TargetStatement.NormRelationSharpPHard G K := by
  obtain ⟨C⟩ := compilers_of_real_three D hD h3 β c d hβ hcd
  exact ResourceCountingTransfer.sharpP_hard C K hK

theorem sharpP_hard_of_complex_three {G : Library}
    (h3 : ComplexControl (physicalLie G 3))
    (β : Gadget G 2 0) (c d : ℂ) (hβ : IsOddCap β c d) (hcd : c*d ≠ 0)
    (K : ℝ) (hK : 1<K) : TargetStatement.NormRelationSharpPHard G K := by
  obtain ⟨C⟩ := compilers_of_complex_three h3 β c d hβ hcd
  exact ResourceCountingTransfer.sharpP_hard C K hK

end AmplitudeNorm.FullSixWireControl
