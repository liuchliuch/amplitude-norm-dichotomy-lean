import AmplitudeNorm.ActualRealSourceDensity
import AmplitudeNorm.ActualSectorPrimitiveCompilers

namespace AmplitudeNorm.FramedRealSectorDensity
open Matrix ActualSectorCompilerSource ActualRealSourceDensity RealProjectiveSource
open PhysicalRestrictionClosure PhysicalSectorInversion FramedSectorControl
open scoped Matrix.Norms.L2Operator MatrixGroups

variable {G : Library} {n : ℕ} (s : Finset (Bits n)) [Nonempty s]

theorem framed_closure_eq (u : GL s ℂ) :
    (conjugateClosure (restrictionClosure G s) u : Set (Matrix s s ℂ)) =
      closure (scalarSaturation (framedSectorMatrices G s u)) := by
  apply Set.Subset.antisymm
  · intro M hM
    have h := framed_closure s u hM
    simpa [frameMap,conjugateClosure,conjugateHom,mul_assoc] using h
  · apply closure_minimal _ (conjugateClosure_closed _ isClosed_closure u)
    rintro M ⟨B,⟨C,⟨T,hT,hC⟩,hB⟩,c,hc,rfl⟩
    change (u : Matrix s s ℂ)*(c • B)*(↑u⁻¹ : Matrix s s ℂ) ∈ restrictionClosure G s
    rw [← hB,hC]
    have he : (u : Matrix s s ℂ)*(c • frameMap u (restrict s T.matrix))*(↑u⁻¹ : Matrix s s ℂ) =
        c • restrict s T.matrix := by simp [frameMap,Matrix.mul_smul,Matrix.smul_mul,mul_assoc]
    rw [he]
    exact subset_closure ⟨T,hT,c,hc,rfl⟩

/-- The projectively-real branch gives an actual algebraic real source family,
using the same diagonal frame as its real-SL control theorem. -/
theorem real_density (D : DiagonalUnaryFrame) (hD : ∀ b, IsAlgebraic ℚ (D.entry b))
    (s : Finset (Bits 6)) [Nontrivial s] (hcard : 3 ≤ Fintype.card s)
    (hSL : (RealComplexControlIntegration.realSLtoComplexGL (ι := s)).range ≤ framedSectorGroup D G s)
    (hreal : ∀ w : GL s ℂ, w ∈ framedSectorGroup D G s →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, (c*(w : Matrix s s ℂ) i j).im = 0) :
    ∀ Q : SpecialLinearGroup s ℝ, Q.toPGL ∈ closure
      (ProjGenLinGroup.mk '' (realUnits (framedSectorMatrices G s (sectorFrameUnit D s)) : Set (GL s ℝ))) := by
  let u := sectorFrameUnit D s
  let S := conjugateClosure (restrictionClosure G s) u
  apply density_of_real_branch hcard (framedSectorMatrices G s u) S
  · obtain ⟨hu,hi⟩ := sectorFrame_algebraic D hD s
    exact fun M hM => framedSector_algebraic s u hu hi hM
  · exact conjugateClosure_closed _ isClosed_closure _
  · exact framed_closure_eq s u
  · intro w hw
    exact (reversible_conjugate _ _ _).2 (hSL hw)
  · intro w hw
    exact hreal w ((reversible_conjugate _ _ _).1 hw)

end AmplitudeNorm.FramedRealSectorDensity
