import AmplitudeNorm.CoherentMeasurementRecoveryCircuitRaySupplyEndpoint

noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open CoherentControl ProjectiveGrid

def pairConjugate (v : ℂ × ℂ) : ℂ × ℂ := (star v.1, star v.2)

theorem pairConjugate_involutive : Function.Involutive pairConjugate := by
  intro v
  simp [pairConjugate]

theorem canonicalPair_conjugate {v : ℂ × ℂ} (hv : CanonicalPair v) : CanonicalPair (pairConjugate v) := by
  rcases hv with rfl | hv
  · simp [CanonicalPair, pairConjugate]
  · exact Or.inr (by simp [pairConjugate, hv])

theorem pairState_conjugate (v : ℂ × ℂ) : pairState (pairConjugate v) = (pairEffect v).conjTranspose := by
  funext x z
  cases h : x 0 <;> simp [pairState, pairConjugate, pairEffect, Matrix.conjTranspose_apply, h]

/-- Canonical preparable state rays, kept distinct from canonical effect rays. -/
def canonicalPreparationRays (G : Library) : Set (ℂ × ℂ) := pairConjugate '' canonicalEffectRays G

theorem canonicalPreparationRays_nonzero {G : Library} {s : ℂ × ℂ}
    (hs : s ∈ canonicalPreparationRays G) : NonzeroRay s := by
  obtain ⟨v, hv, rfl⟩ := hs
  exact canonicalPair_nonzero (canonicalPair_conjugate hv.1)

theorem canonicalPreparationRays_distinct {G : Library} {s t : ℂ × ℂ}
    (hs : s ∈ canonicalPreparationRays G) (ht : t ∈ canonicalPreparationRays G) (hne : s ≠ t) :
    DistinctRays s t := by
  obtain ⟨v, hv, rfl⟩ := hs
  obtain ⟨w, hw, rfl⟩ := ht
  exact canonicalPair_distinct (canonicalPair_conjugate hv.1) (canonicalPair_conjugate hw.1) hne

theorem canonicalPreparationRays_available {G : Library} {s : ℂ × ℂ}
    (hs : s ∈ canonicalPreparationRays G) : pairState s ∈ rectangularClosure G 0 1 := by
  obtain ⟨v, hv, rfl⟩ := hs
  rw [pairState_conjugate]
  exact hv.2.1

theorem canonicalPreparationRays_infinite {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence) :
    (canonicalPreparationRays G).Infinite :=
  (canonicalEffectRays_infinite
    (CoherentControlRecovery.filter_coherence_infinite_orthogonal_rays hfilter hcoh)).image
    pairConjugate_involutive.injective.injOn

end AmplitudeNorm.CoherentMeasurementRecovery
