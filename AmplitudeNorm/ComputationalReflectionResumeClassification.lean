import AmplitudeNorm.ComputationalReflectionCommonFrame
import AmplitudeNorm.EasyClassificationMachine
import AmplitudeNorm.NoncoherentHardness

/-!
The complete original-library dichotomy in the computational (no forward
coherence) branch. The common-frame reconstruction is supplied by the actual
reflection family, without assuming a frame, a filter, a density statement,
or a compiler.
-/
namespace AmplitudeNorm.ComputationalReflectionResume

/-- The original no-filter hypothesis exhausts the computational branch by
two of the paper's easy classes. The product-preserving disjunct is not needed. -/
theorem isEasy_of_no_filter {G : Library} (hcoh : ¬ G.HasForwardCoherence)
    (hf : ¬ G.HasUnaryFilter) : G.IsEasy := by
  rcases ComputationalReflection.monomial_or_commonFrame hcoh hf with hm | hD
  · exact Or.inl hm
  · exact Or.inr (Or.inr hD)

/-- A non-easy computational library has a genuine invertible forward unary
gadget that is not scalar-unitary. No hypothetical filter is supplied. -/
theorem hasUnaryFilter_of_not_isEasy {G : Library}
    (hcoh : ¬ G.HasForwardCoherence) (hne : ¬ G.IsEasy) : G.HasUnaryFilter := by
  by_contra hf
  exact hne (isEasy_of_no_filter hcoh hf)

/-- The common diagonal Clifford frame can be chosen algebraic uniformly for
the complete original native gate list. It is a coordinate change, not a gate. -/
theorem algebraic_common_frame {G : Library} (hcoh : ¬ G.HasForwardCoherence)
    (hf : ¬ G.HasUnaryFilter) (hn : ¬ ∀ g, IsMonomial (G.matrix g)) :
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧
      ∀ g, IsClifford (D.conjugate (G.matrix g)) := by
  obtain ⟨D, hDa, hD⟩ := ComputationalReflection.common_clifford_frame hcoh hf hn
  refine ⟨D, hDa, fun g => ?_⟩
  simpa only [DaggerLibrary.embedCircuit_eval, PhysicalOddExistence.nativeCircuit_eval]
    using hD (G.arity g)
      (DaggerLibrary.embedCircuit (PhysicalOddExistence.nativeCircuit G g))

/-- Original-field, machine-level exact amplitude computation follows directly
from the computational no-filter hypotheses. -/
theorem exactAmplitudeFP_of_no_filter {G : Library}
    (hcoh : ¬ G.HasForwardCoherence) (hf : ¬ G.HasUnaryFilter) :
    TargetStatement.ExactAmplitudeFP G :=
  EasyClassificationMachine.exactAmplitudeFP G (isEasy_of_no_filter hcoh hf)

/-- The original relation-oracle hardness endpoint now needs only non-easiness
in the computational branch, rather than an extra unary-filter premise. -/
theorem sharpP_hard_of_not_isEasy {G : Library}
    (hcoh : ¬ G.HasForwardCoherence) (hne : ¬ G.IsEasy)
    (K : ℝ) (hK : 1 < K) : TargetStatement.NormRelationSharpPHard G K :=
  NoncoherentHardness.sharpP_hard hcoh (hasUnaryFilter_of_not_isEasy hcoh hne) K hK

/-- Both original machine endpoints for every library without forward
coherence. No promise is added to the physical relation at zero. -/
theorem dichotomy {G : Library} (hcoh : ¬ G.HasForwardCoherence) :
    (G.IsEasy → TargetStatement.ExactAmplitudeFP G) ∧
      (¬ G.IsEasy → ∀ K : ℝ, 1 < K → TargetStatement.NormRelationSharpPHard G K) := by
  exact ⟨EasyClassificationMachine.exactAmplitudeFP G,
    fun hne K hK => sharpP_hard_of_not_isEasy hcoh hne K hK⟩

/-- The computational branch reduces the fixed-factor dichotomy to hardness
for coherent libraries outside the three tractable classes. -/
theorem amplitudeNormDichotomy_iff_coherent_hardness :
    TargetStatement.AmplitudeNormDichotomy ↔
      ∀ G : Library, G.HasForwardCoherence → ¬ G.IsEasy →
        ∀ K : ℝ, 1 < K → TargetStatement.NormRelationSharpPHard G K := by
  constructor
  · intro h G _ hne K hK
    exact (h G).2 hne K hK
  · intro h G
    refine ⟨EasyClassificationMachine.exactAmplitudeFP G, fun hne K hK => ?_⟩
    by_cases hcoh : G.HasForwardCoherence
    · exact h G hcoh hne K hK
    · exact sharpP_hard_of_not_isEasy hcoh hne K hK

end AmplitudeNorm.ComputationalReflectionResume
