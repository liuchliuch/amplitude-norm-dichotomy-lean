import AmplitudeNorm.CompactRecoveryCoherentCompact
import AmplitudeNorm.ComputationalReflectionCommonFrame

/-! Original compact rigidity: absence of a unary filter implies one of
exactly the original easy classes, with no auxiliary physical premise. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery

theorem easy_of_no_unary_filter {G : Library} (hG : ¬ G.HasUnaryFilter) : G.IsEasy := by
  classical
  by_cases hc : (DaggerLibrary.library G).HasForwardCoherence
  · exact easy_of_no_filter_and_coherence hG hc
  · have hnc : ¬ G.HasForwardCoherence := by
      rintro ⟨R,h0,h1⟩
      apply hc
      refine ⟨DaggerLibrary.embedGadget R, ?_, ?_⟩
      · simpa only [DaggerLibrary.embedGadget_matrix] using h0
      · simpa only [DaggerLibrary.embedGadget_matrix] using h1
    rcases ComputationalReflection.monomial_or_commonFrame hnc hG with hm | hf
    · exact Or.inl hm
    · exact Or.inr (Or.inr hf)

theorem has_unary_filter_of_not_easy {G : Library} (hG : ¬ G.IsEasy) : G.HasUnaryFilter := by
  by_contra hf
  exact hG (easy_of_no_unary_filter hf)

end AmplitudeNorm.CompactRecovery
