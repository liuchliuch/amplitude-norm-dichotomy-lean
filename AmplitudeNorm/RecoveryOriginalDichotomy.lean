import AmplitudeNorm.RecoveryUnaryAssembly
import AmplitudeNorm.CoherentUnaryLieRecoveryNativeAlternative
import AmplitudeNorm.CoherentRealFrameRecoveryEndpoint

/-! The original amplitude-norm dichotomy, with no auxiliary control,
compiler, frame, genericity, or physical-availability premise. -/
noncomputable section
namespace AmplitudeNorm.RecoveryOriginalDichotomy
open ThreeWireControlExtension PhysicalFlowClosure CoherentUnaryLieRecovery

/-- Original filter, coherence and a native entangler imply exactly the unary
control alternative required by the downstream physical hardness compiler. -/
theorem native_unary_alternative {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (g : Fin G.gateCount) (hg : ¬ IsProductPreserving (G.matrix g)) :
    RecoveryMainAssembly.UnaryAlternative G := by
  by_cases hcomplex : ComplexControl (physicalLie G 1)
  · exact Or.inl hcomplex
  · have hreal := (native_physical_unary_alternative hfilter hcoh g hg).resolve_left hcomplex
    exact Or.inr (CoherentRealFrameRecovery.algebraic_native_real_control_of_real_form
      hfilter hcoh g hg hreal hcomplex)

/-- No filter or entangler hypothesis is added to the original non-easy case. -/
theorem coherent_non_easy_unary_alternative {G : Library}
    (hcoh : G.HasForwardCoherence) (hne : ¬ G.IsEasy) :
    RecoveryMainAssembly.UnaryAlternative G := by
  obtain ⟨hfilter,_,g,hg⟩ := RecoveryMainAssembly.coherent_non_easy_inputs hcoh hne
  exact native_unary_alternative hfilter hcoh g hg

/-- The exact original machine-level target: all three easy classes admit
exact amplitude computation, and every other library has the nonzero-query
relation-oracle #P-hardness endpoint for every fixed approximation factor K>1. -/
theorem amplitudeNormDichotomy : TargetStatement.AmplitudeNormDichotomy := by
  apply RecoveryMainAssembly.amplitudeNormDichotomy_of_coherent_unary_alternative
  intro G hcoh hne _ _ _
  exact coherent_non_easy_unary_alternative hcoh hne

end AmplitudeNorm.RecoveryOriginalDichotomy
