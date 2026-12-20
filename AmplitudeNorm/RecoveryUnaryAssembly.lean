import AmplitudeNorm.RecoveryMainAssembly
import AmplitudeNorm.ThreeWireControlRecoveryNative

/-! All downstream control promotion and machine hardness are connected.
The coherent unary alternative is an explicit premise in this module and
is proved in `RecoveryOriginalDichotomy`. -/
noncomputable section
namespace AmplitudeNorm.RecoveryMainAssembly
open ThreeWireControlExtension PhysicalFlowClosure FramedPhysicalPairing CoherentControl

def UnaryAlternative (G : Library) : Prop :=
  ComplexControl (physicalLie G 1) ∨
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧
      RealControl (framedLie D G 1) ∧ FullSixWireControlRecovery.NativeProjectivelyReal D G

theorem three_wire_of_unary_alternative {G : Library}
    (h : UnaryAlternative G) (hent : ∃ g, ¬IsProductPreserving (G.matrix g)) :
    ThreeWireAlternative G := by
  obtain ⟨g,hg⟩ := hent
  rcases h with hc | ⟨D,hDa,hr,hN⟩
  · exact Or.inl (ThreeWireControlRecovery.complex_three_of_native_entangler hc g hg)
  · exact Or.inr ⟨D,hDa,ThreeWireControlRecovery.real_three_of_native_entangler D hr hN g hg⟩

theorem hardness_of_unary_alternative {G : Library}
    (h : UnaryAlternative G) (hent : ∃ g, ¬IsProductPreserving (G.matrix g))
    (K : ℝ) (hK : 1<K) : TargetStatement.NormRelationSharpPHard G K :=
  hardness_of_three_wire_alternative (three_wire_of_unary_alternative h hent) K hK

/-- This is a conditional final assembly, not a proof of its unary-control
premise. Original non-easiness supplies the filter and native entangler, and
coherence plus filter supplies infinite orthogonal rays. -/
theorem amplitudeNormDichotomy_of_coherent_unary_alternative
    (hunary : ∀ G : Library, G.HasForwardCoherence → ¬G.IsEasy →
      G.HasUnaryFilter → (orthogonalRaySet G).Infinite →
      (∃ g, ¬IsProductPreserving (G.matrix g)) → UnaryAlternative G) :
    TargetStatement.AmplitudeNormDichotomy := by
  apply amplitudeNormDichotomy_of_coherent_control
  intro G hc hne hf hQ he
  exact three_wire_of_unary_alternative (hunary G hc hne hf hQ he) he

end AmplitudeNorm.RecoveryMainAssembly
