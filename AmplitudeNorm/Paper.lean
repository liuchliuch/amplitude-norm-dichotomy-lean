import AmplitudeNorm.MonomialFilter
import AmplitudeNorm.NoFilterProduct
import AmplitudeNorm.NoFilterClifford
import AmplitudeNorm.CompactRecoveryNoFilter
import AmplitudeNorm.ExactProbability
import AmplitudeNorm.ExactMarginal
import AmplitudeNorm.PowerReduction
import AmplitudeNorm.PowerOracleExistence

/-!
# Output probabilities and amplitude magnitudes

These statements use a fixed finite library of algebraic unitary qubit gates.
The growing factor at gate count m is 2^(m^(1-ε)). The exponent parameter
of Amplification.SharpPHard selects the magnitude (1) or its square (2).
All hardness statements require every actual query to have positive output
probability. The growing-factor statements also require at least one gate.
-/

namespace AmplitudeNorm.Paper

open PlanarHom.Complexity

/-- Output-probability dichotomy. A list of wire indices specifies a marginal.
The instance's output string prescribes the bits on those wires. -/
theorem outputProbabilityDichotomy (G : Library) :
    (G.IsEasy →
      (∃ p : RelationalOracle.Instance G → G.fixedField,
        FP (RelationalOracle.circuitCodec G) G.fieldEncoding p ∧
        ∀ i, (p i : ℂ) = ((‖i.amplitude‖ ^ 2 : ℝ) : ℂ)) ∧
      (∃ p : RelationalOracle.Instance G × List ℕ → G.fixedField,
        FP (Marginal.codec G) G.fieldEncoding p ∧
        ∀ i S, (p (i, S) : ℂ) = (Marginal.probability i S : ℂ))) ∧
    (¬ G.IsEasy →
      (∀ ε : ℝ, 0 < ε → ε < 1 → Amplification.SharpPHard G 2 ε) ∧
      (∀ K : ℝ, 1 < K → Probability.SharpPHard G K)) := by
  constructor
  · intro h
    exact ⟨ExactProbability.exactProbabilityFP G h, Marginal.exactMarginalFP G h⟩
  · intro h
    exact ⟨Amplification.hard G h 2 (by decide), Probability.hard G h⟩

/-- An invertible one-qubit postselected map with unequal singular values
exists exactly outside the three tractable classes. -/
theorem unaryFilterCriterion (G : Library) :
    ¬ G.IsEasy ↔ G.HasUnaryFilter := by
  refine ⟨CompactRecovery.has_unary_filter_of_not_easy, ?_⟩
  intro hf he
  rcases he with h | h | h
  · exact Library.not_hasUnaryFilter_of_monomial h hf
  · exact NoFilter.product h hf
  · exact NoFilter.clifford h hf

/-- Exact complex amplitudes on the easy side and hardness for their
magnitudes on the other side. -/
theorem amplitudeMagnitudeDichotomy (G : Library) :
    (G.IsEasy → TargetStatement.ExactAmplitudeFP G) ∧
    (¬ G.IsEasy →
      (∀ ε : ℝ, 0 < ε → ε < 1 → Amplification.SharpPHard G 1 ε) ∧
      (∀ K : ℝ, 1 < K → TargetStatement.NormRelationSharpPHard G K)) := by
  obtain ⟨easy, hard⟩ := RecoveryOriginalDichotomy.amplitudeNormDichotomy G
  exact ⟨easy, fun h => ⟨Amplification.hard G h 1 (by decide), hard h⟩⟩

/-- The growing-factor relations admit polynomially bounded answers on their
promise domains for every library. No efficient choice of oracle is assumed. -/
theorem growingFactorOracles (G : Library) (ε : ℝ) (hε : ε < 1) :
    (∃ p oracle, Amplification.AdmissibleWithBound G 1 ε p oracle) ∧
    (∃ p oracle, Amplification.AdmissibleWithBound G 2 ε p oracle) :=
  ⟨Amplification.exists_admissible_norm G ε hε,
   Amplification.exists_admissible_probability G ε hε⟩

end AmplitudeNorm.Paper
