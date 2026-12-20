import AmplitudeNorm.CoherentRealFrameRecoveryCircleClosure
import AmplitudeNorm.RealCircleRecoveryPhysicalAction
import AmplitudeNorm.RealCircleRecoveryGroupTransport
import AmplitudeNorm.RealCircleRecoveryGroupTransportSameFrame
import AmplitudeNorm.CoherentReversiblePencilRecoveryNative

/-! The real common-frame branch assembled from an original reversible pencil,
the actual real-form unary group, and exclusion of complex unary control. -/
noncomputable section
namespace AmplitudeNorm.CoherentRealFrameRecovery
open Matrix CoherentUnaryLieResume CoherentUnaryLieRecovery
open CoherentReversiblePencilRecovery CoherentMeasurementRecovery CoherentControl
open ThreeWireControlExtension PhysicalFlowClosure FramedPhysicalPairing

/-- Actual framed preparability is exactly the real cone in the noncomplex
branch. No orbit, compiler, genericity, or transitivity premise remains. -/
theorem actual_real_circle_of_pencil {G : Library} {n : ℕ} {W : QMatrix n}
    (P : ReversiblePencilWitness G W) (C : UnaryMatrixˣ)
    (hSL : ((MulAut.conj C).toMonoidHom.comp
      (RealComplexControlIntegration.realSLtoComplexGL (ι := Fin 2))).range ≤ physicalUnaryGroup G)
    (hnot : ¬ ComplexControl (physicalLie G 1)) :
    ∀ v, v∈framedPreparations G C ↔ ProjectivelyRealVector v := by
  have hreal := realSL_le_framedPhysicalGroup G C hSL
  exact real_circle_eq_of_original_pencil P C (framedPreparations G C)
    (framedPreparations_zero G C) (framedPreparations_scale G C)
    (framedPreparations_realSL_action G C hreal) (framedPreparations_anchor G C)
    (fun _ h => h) (isClosed_framedPhysicalGroup G C) hreal
    (not_complexSL_le_framed_of_not_control G C hnot)

/-- One explicitly retained real-form witness yields the same algebraic D for
all native gates and real unary control. Its group containment is in the same U. -/
theorem algebraic_native_control_of_real_form_frame {G : Library} {n : ℕ} {W : QMatrix n}
    (P : ReversiblePencilWitness G W) (hcoh : G.HasForwardCoherence)
    (U : UnaryMatrix) (hl : U.conjTranspose*U=1) (hr : U*U.conjTranspose=1)
    (hreal : ∀ M : UnaryMatrix, M∈physicalUnaryLie G ↔ M.trace=0 ∧
      ∀ i j, ((U*M*U.conjTranspose) i j).im=0)
    (hSL : ((MulAut.conj (⟨U.conjTranspose,U,hl,hr⟩ : UnaryMatrixˣ)).toMonoidHom.comp
      (RealComplexControlIntegration.realSLtoComplexGL (ι := Fin 2))).range ≤ physicalUnaryGroup G)
    (hnot : ¬ ComplexControl (physicalLie G 1)) :
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧
      RealControl (framedLie D G 1) ∧ FullSixWireControlRecovery.NativeProjectivelyReal D G := by
  let C : UnaryMatrixˣ := ⟨U.conjTranspose,U,hl,hr⟩
  have hcirc := actual_real_circle_of_pencil P C hSL hnot
  have hcircle : ∀ w : Fin 2 → ℂ,
      pairState ((U.conjTranspose.mulVec w) 0,(U.conjTranspose.mulVec w) 1) ∈
        rectangularClosure G 0 1 ↔ ProjectivelyRealVector w := hcirc
  exact algebraic_native_control_of_semantic_circle hcoh (boolFrame U)
    (boolFrame_unitary U hl hr).1 (semantic_circle_of_framed_closure U hl hcircle)
    (unitaryRealForm_bool_control G U hreal)

/-- Complete original coherent real-form branch: the native entangler provides
the actual pencil, and the one selected semantic real-form witness supplies
both its group action and its Lie control. No common-frame premise remains. -/
theorem algebraic_native_real_control_of_real_form {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (g : Fin G.gateCount) (hg : ¬IsProductPreserving (G.matrix g))
    (hreal : UnitaryRealForm (physicalUnaryLie G))
    (hnot : ¬ComplexControl (physicalLie G 1)) :
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧
      RealControl (framedLie D G 1) ∧ FullSixWireControlRecovery.NativeProjectivelyReal D G := by
  obtain ⟨P⟩ := native_nonconstant_reversible_pencil hfilter hcoh g hg
  obtain ⟨U,hl,hr,hreal⟩ := hreal
  exact algebraic_native_control_of_real_form_frame P hcoh U hl hr hreal
    (physicalUnary_real_SL_in_frame G U hl hr hreal) hnot

end AmplitudeNorm.CoherentRealFrameRecovery
