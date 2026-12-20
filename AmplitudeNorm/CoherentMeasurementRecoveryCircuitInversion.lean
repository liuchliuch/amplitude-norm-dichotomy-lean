import AmplitudeNorm.CoherentMeasurementRecoveryCircuitSource

/-! Original ordered-unitary-circuit interface for generic free-input inverses.
All polynomial entry degrees, determinant degrees, physical availability and
initial scaled-isometry hypotheses are derived from the actual construction. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial CoherentControl ProjectiveGrid
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Actual-circuit generic inversion. The last input/output is retained; k is
a different, free product input. Fixed input states need only be nonzero and
preparable in closure. Q supplies infinitely many orthogonal measurement rays.
P is the requested original multihomogeneous witness.

No polynomial representation, total-witness degree, initial availability,
initial isometry, minor, selected branch, or recursive certificate premise is
required: all are derived below from the literal circuit/product input source.
-/
theorem actual_circuit_generic_inverse {G : Library} (Q : RaySupply G)
    (hcoord : ∀ v ∈ Q.rays, ∀ b,
      Q.effect v Fin.elim0 (fun _ => b) = if b then v.2 else v.1)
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
    ∃ E : Fin n → ℂ × ℂ, (∀ i, E i ∈ Q.rays) ∧
      ∃ B : Set (ℂ × ℂ), B.Finite ∧ B ⊆ R ∧ ∀ s ∈ R \ B,
        freeEval s (specializeBoundaries n P E) ≠ 0 ∧
        FullRankClosedBranch G n ((circuitFreeSource C k fixed).map (freeEval s))
          (fun i => Q.effect (E i)) (fun i => Q.effect (Q.partner (E i))) ∧
        measureClosedToUnary n ((circuitFreeSource C k fixed).map (freeEval s))
          (fun i => Q.effect (E i)) ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
        (measureClosedToUnary n ((circuitFreeSource C k fixed).map (freeEval s))
          (fun i => Q.effect (E i)))⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  exact generic_inversion_with_free_input Q hcoord R hnz hdist n
    (circuitFreeSource C k fixed) 1 (circuitFreeSource_homogeneous C k fixed)
    P (fun i => d i+2) (e+(1+1))
    (total_witness_output_homogeneous n _ P d hPdegree)
    (total_witness_free_homogeneous n _ 1 (circuitFreeSource_homogeneous C k fixed) P e hPfree)
    (mul_ne_zero hP hdet)
    (fun s hs => circuitFreeSource_available C k fixed hprep s (hR s hs))
    (fun s hs => circuitFreeSource_isometry C k fixed hfixed s (hnz s hs))

end AmplitudeNorm.CoherentMeasurementRecovery
