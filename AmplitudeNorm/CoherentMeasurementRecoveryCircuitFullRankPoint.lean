import AmplitudeNorm.CoherentReversiblePencilRecoveryEndpoint
import AmplitudeNorm.CoherentMeasurementRecoveryCircuitRaySupplyPreparation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial CoherentControl ProjectiveGrid
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Original filter/coherence hypotheses supply BOTH the infinite physical
measurement grid and the infinite physical preparation grid. This pointwise
endpoint is suitable for nonzero entry-product and pencil witnesses. -/
theorem actual_unitary_generic_inverse_original_point_full_rank {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (n : ℕ) (U : QMatrix (n+1))
    (hunitary : U.conjTranspose * U = 1) (hphysical : U ∈ rectangularClosure G (n+1) (n+1))
    (k : Fin n) (fixed : Fin n → ℂ × ℂ)
    (hfixed : ∀ i, i ≠ k → NonzeroRay (fixed i))
    (hprep : ∀ i, i ≠ k → pairState (fixed i) ∈ rectangularClosure G 0 1)
    (P : MvPolynomial (BoundaryVariables Bool n) ℂ) (d : Fin n → ℕ) (e : ℕ)
    (hPdegree : BoundaryHomogeneous n P d)
    (hPfree : ∀ a ∈ P.support, a (baseVariable n false) + a (baseVariable n true) = e)
    (hP : P ≠ 0) (hdet : (formalOutput n (unitaryFreeSource U k fixed)).det ≠ 0) :
    ∃ E : Fin n → ℂ × ℂ, ∃ s ∈ canonicalPreparationRays G, (∀ i, E i ∈ canonicalEffectRays G) ∧
      freeEval s (specializeBoundaries n P E) ≠ 0 ∧
      (measureClosedToUnary n ((unitaryFreeSource U k fixed).map (freeEval s))
        (fun i => pairEffect (E i))).det ≠ 0 ∧
      measureClosedToUnary n ((unitaryFreeSource U k fixed).map (freeEval s))
        (fun i => pairEffect (E i)) ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
      (measureClosedToUnary n ((unitaryFreeSource U k fixed).map (freeEval s))
        (fun i => pairEffect (E i)))⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  obtain ⟨E,hE,B,hB,_,hgood⟩ := actual_unitary_generic_inverse hfilter hcoh
    (canonicalPreparationRays G)
    (fun _ hs => canonicalPreparationRays_nonzero hs)
    (fun _ hs _ ht hne => canonicalPreparationRays_distinct hs ht hne)
    (fun _ hs => canonicalPreparationRays_available hs)
    n U hunitary hphysical k fixed hfixed hprep P d e hPdegree hPfree hP hdet
  obtain ⟨s,hs⟩ := ((canonicalPreparationRays_infinite hfilter hcoh).sdiff hB).nonempty
  obtain ⟨hw,hfull,ht,hi⟩ := hgood s hs
  exact ⟨E,s,hs.1,hE,hw,
    CoherentReversiblePencilRecovery.fullRankClosedBranch_det_ne_zero n _ _ _ hfull,ht,hi⟩

end AmplitudeNorm.CoherentMeasurementRecovery
