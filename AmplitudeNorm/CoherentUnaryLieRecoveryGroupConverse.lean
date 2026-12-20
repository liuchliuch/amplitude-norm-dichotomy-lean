import AmplitudeNorm.CoherentUnaryLieRecoveryControlBridge

/-! The converse from actual SL₂(C) containment to full infinitesimal control.
Elementary transvection flows avoid requiring an unavailable general det-exp
identity. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume ClosedSubgroupLie
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

theorem physical_complexControl_of_SL (G : Library)
    (hSL : (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin 2) ℂ →* UnaryMatrixˣ).range ≤
      physicalUnaryGroup G) :
    ThreeWireControlExtension.ComplexControl (PhysicalFlowClosure.physicalLie G 1) := by
  apply (physicalUnary_full_iff_complexControl G).mp
  have hE (i j : Fin 2) (hij : i ≠ j) (z : ℂ) : Matrix.single i j z ∈ physicalUnaryLie G := by
    apply (physicalUnaryLie_iff_closedGroup G _).mpr
    refine ⟨?_,Matrix.trace_single_eq_of_ne i j z hij⟩
    apply (mem_closedMatrixLieSubalgebra_iff _ _ _).mpr
    intro t
    let E := Matrix.SpecialLinearGroup.transvection hij ((t : ℂ) * z)
    refine ⟨Matrix.SpecialLinearGroup.toGL E,hSL ⟨E,rfl⟩,?_⟩
    change 1 + Matrix.single i j ((t : ℂ) * z) = NormedSpace.exp (t • Matrix.single i j z)
    simp [Matrix.smul_single,Complex.real_smul,SpecialLinearGeneration.exp_single hij]
  intro M hM
  have hdiag := (physicalUnaryLie G).lie_mem (hE 0 1 (by decide) (M 0 0)) (hE 1 0 (by decide) 1)
  have hsum := (physicalUnaryLie G).add_mem
    ((physicalUnaryLie G).add_mem hdiag (hE 0 1 (by decide) (M 0 1)))
    (hE 1 0 (by decide) (M 1 0))
  convert hsum using 1
  ext i j
  have ht : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace,Fin.sum_univ_two] using hM
  fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply]
  linear_combination ht

theorem physical_complexControl_iff_SL (G : Library) :
    ThreeWireControlExtension.ComplexControl (PhysicalFlowClosure.physicalLie G 1) ↔
      (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin 2) ℂ →* UnaryMatrixˣ).range ≤
        physicalUnaryGroup G := by
  exact ⟨fun h => physicalUnary_complex_SL G ((physicalUnary_full_iff_complexControl G).mpr h),
    physical_complexControl_of_SL G⟩

end AmplitudeNorm.CoherentUnaryLieRecovery
