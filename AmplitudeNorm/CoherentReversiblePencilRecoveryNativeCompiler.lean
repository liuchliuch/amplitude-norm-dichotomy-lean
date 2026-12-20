import AmplitudeNorm.CoherentReversiblePencilRecoveryNative
import AmplitudeNorm.CoherentUnaryLieRecoveryCompilerAdapter

/-! The original native nonconstant-pencil theorem in the exact interface
used by the physical unary Lie classification. Coefficients may be singular. -/
noncomputable section
namespace AmplitudeNorm.CoherentReversiblePencilRecovery
open CoherentUnaryLieRecovery CoherentUnaryLieResume CompactUnary

 theorem native_general_available_pencil {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (g : Fin G.gateCount) (hg : ¬IsProductPreserving (G.matrix g)) :
    ∃ A B : UnaryMatrix, ∃ F : Set (Fin 2 → ℂ),
      IndependentPencil A B ∧ F.Finite ∧ (∀ w ∈ F, w ≠ 0) ∧
      GeneralAvailablePencilCompiler G A B F := by
  obtain ⟨P⟩ := native_nonconstant_reversible_pencil hfilter hcoh g hg
  exact ⟨finUnary P.A₀,finUnary P.A₁,exceptionalVectors P.exceptions,
    compiler_data_of_canonical_output P.A₀ P.A₁ P.row₀ P.row₁ P.independent
      P.exceptions P.exceptions_finite P.exceptions_preparable P.canonical_available⟩

end AmplitudeNorm.CoherentReversiblePencilRecovery
