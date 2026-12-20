import AmplitudeNorm.CoherentUnaryLieRecoveryBranchElimination
import AmplitudeNorm.CoherentReversiblePencilRecoveryNativeCompiler
import AmplitudeNorm.CoherentControlRecoveryMonomialFramePorts

/-! The actual physical unary alternative from only the original filter,
coherence and native entangling-gate hypotheses. No abstract compiler,
nonzero-Lie, frame, normalizer, or group alternative is supplied as an input. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open CoherentUnaryLieResume

theorem native_no_unitary_monomial_frame {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (g : Fin G.gateCount) (hg : ¬ IsProductPreserving (G.matrix g)) :
    NoUnitaryMonomialFrame G := by
  intro V hVl hVr
  exact CoherentControlRecovery.native_entangler_no_monomial_frame hfilter hcoh g hg V hVl hVr

/-- Physical unary Lie classification with all generic compilation, finite-ray
orbit, projective accumulation, toral and compact exclusions discharged from the
original library assumptions. The real branch is still a semantic unitary frame;
algebraic diagonal/native reality is the separate remaining real-frame step. -/
theorem native_physical_unary_alternative {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (g : Fin G.gateCount) (hg : ¬ IsProductPreserving (G.matrix g)) :
    ThreeWireControlExtension.ComplexControl (PhysicalFlowClosure.physicalLie G 1) ∨
      UnitaryRealForm (physicalUnaryLie G) := by
  obtain ⟨A,B,F,hi,hF,hFn,hcompile⟩ :=
    CoherentReversiblePencilRecovery.native_general_available_pencil hfilter hcoh g hg
  exact physical_unary_alternative_of_general_compiler hfilter hcoh A B hi F hF hFn hcompile
    (native_no_unitary_monomial_frame hfilter hcoh g hg)

end AmplitudeNorm.CoherentUnaryLieRecovery
