import AmplitudeNorm.CoherentControlRecoveryMonomialFramePhysical
import AmplitudeNorm.CoherentMeasurementRecoveryCircuitFullRankPoint

/-! No-free-input generic inversion. All input ancillas may be fixed before
measurement selection; the auxiliary polynomial parameter is constant and
never requires an additional physical wire. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open MvPolynomial CoherentMeasurementRecovery CoherentControl ProjectiveGrid
open CoherentReversiblePencilRecovery

theorem constant_source_generic_inverse {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (n : ℕ) (A : Matrix (Bits (n+1)) (Bits 1) ℂ)
    (hA : A ∈ rectangularClosure G 1 (n+1))
    (c : ℝ) (hc : 0 < c) (hiso : A.conjTranspose * A = (c : ℂ) • 1)
    (P : MvPolynomial (BoundaryVariables Bool n) ℂ) (d : Fin n → ℕ)
    (hp : BoundaryHomogeneous n P d)
    (hf : ∀ a ∈ P.support, a (baseVariable n false)+a (baseVariable n true)=0)
    (hP : P ≠ 0) (hdet : (formalOutput n (A.map (C : ℂ →+* MvPolynomial Bool ℂ))).det ≠ 0) :
    ∃ E : Fin n → ℂ × ℂ, ∃ s ∈ canonicalPreparationRays G,
      (∀ i, E i ∈ canonicalEffectRays G) ∧
      freeEval s (specializeBoundaries n P E) ≠ 0 ∧
      (measureClosedToUnary n A (fun i => pairEffect (E i))).det ≠ 0 ∧
      measureClosedToUnary n A (fun i => pairEffect (E i)) ∈
        PhysicalFlowClosure.physicalClosure G 1 ∧
      (measureClosedToUnary n A (fun i => pairEffect (E i)))⁻¹ ∈
        PhysicalFlowClosure.physicalClosure G 1 := by
  have he (s : ℂ × ℂ) : (A.map (C : ℂ →+* MvPolynomial Bool ℂ)).map (freeEval s) = A := by
    ext i j
    simp [freeEval]
  have hh : ∀ i j, FreeHomogeneous (A.map (C : ℂ →+* MvPolynomial Bool ℂ) i j) 0 := by
    intro i j
    exact isWeightedHomogeneous_C _ _
  obtain ⟨E,hE,B,hB,hBR,hgood⟩ := generic_inversion_with_free_input
    (originalRaySupply hfilter hcoh) (fun _ _ _ => rfl)
    (canonicalPreparationRays G) (fun _ hs => canonicalPreparationRays_nonzero hs)
    (fun _ hs _ ht hn => canonicalPreparationRays_distinct hs ht hn)
    n (A.map C) 0 hh P (fun i => d i+2) (0+(0+0))
    (total_witness_output_homogeneous n _ P d hp)
    (total_witness_free_homogeneous n _ 0 hh P 0 hf)
    (mul_ne_zero hP hdet)
    (fun s _ => by rw [he]; exact hA)
    (fun s _ => by rw [he]; exact ⟨c,hc,hiso⟩)
  obtain ⟨s,hs⟩ := ((canonicalPreparationRays_infinite hfilter hcoh).sdiff hB).nonempty
  have hg := hgood s hs
  rw [he] at hg
  exact ⟨E,s,hs.1,hE,hg.1,fullRankClosedBranch_det_ne_zero n _ _ _ hg.2.1,hg.2.2⟩

/-- Product ancillas need only be available states. This theorem does not
assume their tensor product is a unitary gate. -/
theorem fixed_inputs_generic_inverse {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (n : ℕ) (U : QMatrix (n+1)) (hU : U.conjTranspose * U = 1)
    (hphysical : U ∈ rectangularClosure G (n+1) (n+1))
    (v : Fin n → ℂ × ℂ) (hv : ∀ i, NonzeroRay (v i))
    (hprep : ∀ i, pairState (v i) ∈ rectangularClosure G 0 1)
    (P : MvPolynomial (BoundaryVariables Bool n) ℂ) (d : Fin n → ℕ)
    (hp : BoundaryHomogeneous n P d)
    (hf : ∀ a ∈ P.support, a (baseVariable n false)+a (baseVariable n true)=0)
    (hP : P ≠ 0)
    (hdet : (formalOutput n
      ((U * inputFromVector (fun x => boundaryProductState (fun i => pairState (v i)) x Fin.elim0)).map
        (C : ℂ →+* MvPolynomial Bool ℂ))).det ≠ 0) :
    ∃ E : Fin n → ℂ × ℂ, ∃ s ∈ canonicalPreparationRays G,
      (∀ i, E i ∈ canonicalEffectRays G) ∧
      freeEval s (specializeBoundaries n P E) ≠ 0 ∧
      ∃ u : CoherentUnaryLieResume.UnaryMatrixˣ,
        u ∈ CoherentUnaryLieRecovery.physicalUnaryGroup G ∧
        (u : CoherentUnaryLieResume.UnaryMatrix) = CompactUnary.finUnary
          (measureClosedToUnary n
            (U * inputFromVector (fun x => boundaryProductState (fun i => pairState (v i)) x Fin.elim0))
            (fun i => pairEffect (E i))) := by
  let w : Bits n → ℂ := fun x => boundaryProductState (fun i => pairState (v i)) x Fin.elim0
  have hn : w ≠ 0 := product_pairs_ne_zero v hv
  obtain ⟨c,hc,hg⟩ := inputFromVector_scaled_isometry w hn
  have hiso : (U * inputFromVector w).conjTranspose * (U * inputFromVector w) = (c : ℂ) • 1 := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = (inputFromVector w).conjTranspose * (U.conjTranspose * U) * inputFromVector w := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.mul_one, hg]
  have ha : U * inputFromVector w ∈ rectangularClosure G 1 (n+1) := by
    apply rectangular_mul hphysical
    apply inputFromVector_available
    exact boundaryProductState_available _ hprep
  obtain ⟨E,s,hs,hE,hP',hd,hT,hi⟩ := constant_source_generic_inverse hfilter hcoh n
    (U * inputFromVector w) ha c hc hiso P d hp hf hP hdet
  exact ⟨E,s,hs,hE,hP',physical_group_of_unary_inverse _ hd hT hi⟩

end AmplitudeNorm.CoherentControlRecovery
