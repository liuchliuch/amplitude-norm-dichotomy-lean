import AmplitudeNorm.CompactRecoveryNoFilter
import AmplitudeNorm.CoherentControlRecoveryInfiniteOrthogonal
import AmplitudeNorm.ComputationalReflectionResumeClassification
import AmplitudeNorm.FullSixWireControlResumeNoCapCompiler
import AmplitudeNorm.FullSixWireControlRecoveryNoNative

/-! Conditional theorem assembly from physical control. The control premise
is discharged in `RecoveryOriginalDichotomy`; this module supplies the
downstream reduction and the no-filter and infinite-ray implications. -/
noncomputable section
namespace AmplitudeNorm.RecoveryMainAssembly
open ThreeWireControlExtension PhysicalFlowClosure FramedPhysicalPairing CoherentControl

/-- Exact downstream control interface. A frame is a coordinate certificate,
not an available gate, and its algebraicity is needed by the compiler. -/
def ThreeWireAlternative (G : Library) : Prop :=
  ComplexControl (physicalLie G 3) ∨
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧
      RealControl (framedLie D G 3)

/-- These physical inputs now follow from the original non-easy coherent
library, without auxiliary hypotheses. -/
theorem coherent_non_easy_inputs {G : Library}
    (hcoh : G.HasForwardCoherence) (hne : ¬G.IsEasy) :
    G.HasUnaryFilter ∧ (orthogonalRaySet G).Infinite ∧
      ∃ g, ¬IsProductPreserving (G.matrix g) := by
  have hf := CompactRecovery.has_unary_filter_of_not_easy hne
  refine ⟨hf,CoherentControlRecovery.filter_coherence_infinite_orthogonal_rays hf hcoh,?_⟩
  by_contra hn
  push Not at hn
  exact hne (Or.inr (Or.inl hn))

theorem hardness_of_three_wire_alternative {G : Library}
    (hcontrol : ThreeWireAlternative G) (K : ℝ) (hK : 1<K) :
    TargetStatement.NormRelationSharpPHard G K := by
  rcases hcontrol with hc | ⟨D,hDa,hr⟩
  · exact FullSixWireControlResume.sharpP_hard_of_complex_three_no_cap hc K hK
  · exact FullSixWireControlRecovery.sharpP_hard_of_real_control D hDa hr K hK

/-- The fixed-factor dichotomy follows from coherent three-wire control.
The native unary alternative and its promotion supply this hypothesis
in the final assembly. -/
theorem amplitudeNormDichotomy_of_coherent_control
    (hcontrol : ∀ G : Library, G.HasForwardCoherence → ¬G.IsEasy →
      G.HasUnaryFilter → (orthogonalRaySet G).Infinite →
      (∃ g, ¬IsProductPreserving (G.matrix g)) → ThreeWireAlternative G) :
    TargetStatement.AmplitudeNormDichotomy := by
  apply ComputationalReflectionResume.amplitudeNormDichotomy_iff_coherent_hardness.mpr
  intro G hc hne K hK
  obtain ⟨hf,hQ,hent⟩ := coherent_non_easy_inputs hc hne
  exact hardness_of_three_wire_alternative (hcontrol G hc hne hf hQ hent) K hK

end AmplitudeNorm.RecoveryMainAssembly
