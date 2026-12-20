import AmplitudeNorm.FramedRealSectorDensity
import AmplitudeNorm.RealSourceCoordinateTransport
import AmplitudeNorm.ActualRealPrimitiveCompilers
import AmplitudeNorm.ResourceCountingTransfer
import AmplitudeNorm.PhysicalOddExistence

/-! The original no-coherence/unary-filter branch supplies the actual finite
resource compilers and hence unrestricted-zero relation-oracle #P hardness. -/
noncomputable section
namespace AmplitudeNorm.NoncoherentHardness
open Matrix SelectedSectorWords FramedSectorControl PhysicalRestrictionClosure
open ActualSectorCompilerSource DualRailResource
open scoped MatrixGroups Matrix.Norms.L2Operator

/-- The weight branch needs no change of physical frame. -/
def identityFrame : DiagonalUnaryFrame := ⟨fun _ => 1,by intro b; simp⟩

@[simp] theorem identityFrame_algebraic (b : Bool) : IsAlgebraic ℚ (identityFrame.entry b) :=
  isAlgebraic_one

@[simp] theorem identityFrame_unit {n : ℕ} (s : Finset (Bits n)) : sectorFrameUnit identityFrame s = 1 := by
  apply Units.ext
  change Matrix.diagonal (fun x : s => identityFrame.tensorEntry x.val) = 1
  simp [identityFrame,DiagonalUnaryFrame.tensorEntry]

@[simp] theorem identityFrame_group (G : Library) {n : ℕ} (s : Finset (Bits n)) :
    framedSectorGroup identityFrame G s = sectorGroup G s := by
  apply Subgroup.ext
  intro w
  change (sectorFrameUnit identityFrame s * w * (sectorFrameUnit identityFrame s)⁻¹ ∈ sectorGroup G s) ↔ _
  simp

/-- A single chosen frame is used for real control, classification, actual
source density, and extraction. Neither branch treats a closure point as a gate. -/
theorem compilers_of_real_sector {G : Library} {n : ℕ}
    (D : DiagonalUnaryFrame) (hD : ∀ b, IsAlgebraic ℚ (D.entry b))
    (s : Finset (Bits 6)) [Nontrivial s] (hcard : 3 ≤ Fintype.card s)
    (e : Option (Fin n) ≃ s) (hcover : ∀ w, weight w = 3 → w ∈ s)
    (hSL : (RealComplexControlIntegration.realSLtoComplexGL (ι := s)).range ≤ framedSectorGroup D G s)
    (β : Gadget G 2 0) (c d : ℂ) (hβ : IsOddCap β c d) (hcd : c*d ≠ 0) :
    Nonempty (ResourceSimulationGlobal.Compilers G) := by
  rcases ClosedGroupComplexAlternative.complex_SL_or_projectively_real
    (framedSectorGroup D G s) (framedSectorGroup_closed D G s) hSL with hcomplex | hreal
  · have hlocal := complex_primitive_family D hD s e hcover hcomplex β c d hβ hcd
    exact ⟨fun P => Classical.choice (ResourcePrimitiveCompiler.exists_dyadic (hlocal P))⟩
  · have hdense := FramedRealSectorDensity.real_density D hD s hcard hSL hreal
    have hcoordinates := coordinate_real_density e (framedSectorMatrices G s (sectorFrameUnit D s)) hdense
    have hlocal := real_primitive_family D hD s e hcover hcoordinates β c d hβ hcd
    exact ⟨fun P => Classical.choice (ResourcePrimitiveCompiler.exists_dyadic (hlocal P))⟩

/-- All six required physical dyadic compilers follow from the original
no-coherence and unary-filter hypotheses, without any control or density premise. -/
theorem exists_compilers {G : Library} (hG : ¬ G.HasForwardCoherence) (hf : G.HasUnaryFilter) :
    Nonempty (ResourceSimulationGlobal.Compilers G) := by
  obtain ⟨cup,β,a,b,c,d,ha,hb,hc,hd,hcup,hcap⟩ := PhysicalOddExistence.exists_odd_resources hG hf
  have hβ : IsOddCap β c d := by
    intro x
    rw [hcap]
    cases h0 : x 0 <;> cases h1 : x 1 <;>
      simp [OddResourceInverse.odd,DualRail.oddCap,h0,h1]
  by_cases hW : AllSelectedWeight G
  · have hSL : (RealComplexControlIntegration.realSLtoComplexGL (ι := SixWeightConnectivity.Vertex)).range ≤
        framedSectorGroup identityFrame G sixWeight := by
      rw [identityFrame_group]
      exact RealComplexControlIntegration.sixWeight_real_SL hG hf hW
    apply compilers_of_real_sector identityFrame identityFrame_algebraic sixWeight (by decide)
      weightCoordinates _ hSL β c d hβ (mul_ne_zero hc hd)
    intro w hw
    simp [sixWeight,sector,hw]
  · obtain ⟨D,hD,hD0,hSL⟩ := SixOddMatrixUnits.sixOdd_real_SL hG hf hW
    apply compilers_of_real_sector D hD sixOdd (by decide) oddCoordinates _ hSL β c d hβ (mul_ne_zero hc hd)
    intro w hw
    simp [sixOdd,sector,hw]

/-- Genuine #P hardness for every fixed K>1 in the original physical library.
The oracle remains unrestricted at zero and every rational answer encoding is charged. -/
theorem sharpP_hard {G : Library} (hG : ¬ G.HasForwardCoherence) (hf : G.HasUnaryFilter)
    (K : ℝ) (hK : 1 < K) : TargetStatement.NormRelationSharpPHard G K := by
  obtain ⟨C⟩ := exists_compilers hG hf
  exact ResourceCountingTransfer.sharpP_hard C K hK

end AmplitudeNorm.NoncoherentHardness
