import AmplitudeNorm.CoherentMeasurementRecoveryCircuitRaySupplyStates
import AmplitudeNorm.CoherentControlRecoveryInfiniteOrthogonal

/-! Original filter/coherence hypotheses supply the canonical physical
orthogonal measurements. The infinite-Q theorem is imported, not reproved. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial CoherentControl ProjectiveGrid
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

def originalRaySupply {G : Library} (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence) :
    RaySupply G := raySupplyOfInfinite
      (CoherentControlRecovery.filter_coherence_infinite_orthogonal_rays hfilter hcoh)

/-- Direct actual-circuit generic inverse endpoint under the original filter
and coherence hypotheses. No supplied RaySupply, matrix representation,
initial Gram/isometry, rank certificate or preselected measurement is needed.
The requested witness P and nonzero literal contraction determinant are the
standard generic-inversion hypotheses. -/
theorem actual_circuit_generic_inverse_of_filter_coherence {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (R : Set (ℂ × ℂ)) (hnz : ∀ s ∈ R, NonzeroRay s)
    (hdist : ∀ v ∈ R, ∀ w ∈ R, v ≠ w → DistinctRays v w)
    (hR : ∀ s ∈ R, pairState s ∈ rectangularClosure G 0 1)
    (n : ℕ) (C : Circuit G (n+1)) (k : Fin n) (fixed : Fin n → ℂ × ℂ)
    (hfixed : ∀ i, i ≠ k → NonzeroRay (fixed i))
    (hprep : ∀ i, i ≠ k → pairState (fixed i) ∈ rectangularClosure G 0 1)
    (P : MvPolynomial (BoundaryVariables Bool n) ℂ) (d : Fin n → ℕ) (e : ℕ)
    (hPdegree : BoundaryHomogeneous n P d)
    (hPfree : ∀ a ∈ P.support, a (baseVariable n false) + a (baseVariable n true) = e)
    (hP : P ≠ 0) (hdet : (formalOutput n (circuitFreeSource C k fixed)).det ≠ 0) :
    ∃ E : Fin n → ℂ × ℂ, (∀ i, E i ∈ canonicalEffectRays G) ∧
      ∃ B : Set (ℂ × ℂ), B.Finite ∧ B ⊆ R ∧ ∀ s ∈ R \ B,
        freeEval s (specializeBoundaries n P E) ≠ 0 ∧
        FullRankClosedBranch G n ((circuitFreeSource C k fixed).map (freeEval s))
          (fun i => pairEffect (E i)) (fun i => pairEffect (rayPartner (E i))) ∧
        measureClosedToUnary n ((circuitFreeSource C k fixed).map (freeEval s))
          (fun i => pairEffect (E i)) ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
        (measureClosedToUnary n ((circuitFreeSource C k fixed).map (freeEval s))
          (fun i => pairEffect (E i)))⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  exact actual_circuit_generic_inverse (originalRaySupply hfilter hcoh)
    (fun _ _ _ => rfl) R hnz hdist hR n C k fixed hfixed hprep P d e
    hPdegree hPfree hP hdet

end AmplitudeNorm.CoherentMeasurementRecovery
