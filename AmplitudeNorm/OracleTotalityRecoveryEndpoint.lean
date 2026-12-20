import AmplitudeNorm.RecoveryOriginalDichotomy
import AmplitudeNorm.OracleTotalityRecovery

/-! The original dichotomy together with nonemptiness of the paper's
polynomial-length relation oracle class for every fixed G and K > 1. -/
namespace AmplitudeNorm.RecoveryOriginalDichotomy

 theorem main_with_total_oracles : TargetStatement.AmplitudeNormDichotomy ∧
    ∀ (G : Library) (K : ℝ), 1 < K →
      ∃ (p : Polynomial ℕ) (oracle : RelationalOracle.Word → RelationalOracle.Word),
        RelationalOracle.AdmissibleWithBound (RelationalOracle.physicalEncoding G)
          K p oracle :=
  ⟨amplitudeNormDichotomy, RelationalOracle.exists_admissible⟩

end AmplitudeNorm.RecoveryOriginalDichotomy
