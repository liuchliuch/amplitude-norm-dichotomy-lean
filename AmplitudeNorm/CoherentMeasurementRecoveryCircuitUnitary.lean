import AmplitudeNorm.CoherentMeasurementRecoveryCircuitRaySupplyEndpoint

/-! A unitary source available in original forward closure need not be an
original native circuit: this interface also accepts justified dagger circuits
and ordered-port realizations without adding them to the gate library. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial CoherentControl ProjectiveGrid CircuitTensor
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

def unitaryFreeSource {n : ℕ} (U : QMatrix (n+1))
    (k : Fin n) (fixed : Fin n → ℂ × ℂ) :
    Matrix (Bits (n+1)) (Bits 1) (MvPolynomial Bool ℂ) :=
  U.map MvPolynomial.C * inputFromVector (freeProductVector k fixed)

theorem unitaryFreeSource_homogeneous {n : ℕ} (U : QMatrix (n+1))
    (k : Fin n) (fixed : Fin n → ℂ × ℂ) :
    ∀ i j, FreeHomogeneous (unitaryFreeSource U k fixed i j) 1 := by
  classical
  intro i j
  apply IsWeightedHomogeneous.sum
  intro z hz
  change IsWeightedHomogeneous _ (MvPolynomial.C (U i z) *
    (freeProductVector k fixed (z ∘ left n 1) *
      (1 : Matrix (Bits 1) (Bits 1) (MvPolynomial Bool ℂ)) (z ∘ right n 1) j)) 1
  by_cases he : z ∘ right n 1 = j
  · simpa [Matrix.one_apply, he] using (freeProductVector_homogeneous k fixed _).C_mul (U i z)
  · simp only [Matrix.one_apply, he, ite_false, mul_zero]
    exact isWeightedHomogeneous_zero ℂ _ _

theorem unitaryFreeSource_eval {n : ℕ} (U : QMatrix (n+1))
    (k : Fin n) (fixed : Fin n → ℂ × ℂ) (s : ℂ × ℂ) :
    (unitaryFreeSource U k fixed).map (freeEval s) =
      U * inputFromVector
        (fun x => boundaryProductState (fun i => pairState (if i=k then s else fixed i)) x Fin.elim0) := by
  classical
  funext i j
  simp only [unitaryFreeSource, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, inputFromVector]
  apply Finset.sum_congr rfl
  intro z hz
  rw [freeProductVector_eval]
  simp [Matrix.one_apply, freeEval]


theorem unitaryFreeSource_available {G : Library} {n : ℕ} (U : QMatrix (n+1))
    (hU : U ∈ rectangularClosure G (n+1) (n+1))
    (k : Fin n) (fixed : Fin n → ℂ × ℂ)
    (hf : ∀ i, i ≠ k → pairState (fixed i) ∈ rectangularClosure G 0 1)
    (s : ℂ × ℂ) (hs : pairState s ∈ rectangularClosure G 0 1) :
    (unitaryFreeSource U k fixed).map (freeEval s) ∈ rectangularClosure G 1 (n+1) := by
  classical
  rw [unitaryFreeSource_eval]
  apply rectangular_mul hU
  apply inputFromVector_available
  change boundaryProductState (fun i => pairState (if i=k then s else fixed i)) ∈ rectangularClosure G 0 n
  apply boundaryProductState_available
  intro i
  by_cases hi : i=k
  · simpa [hi] using hs
  · simpa [hi] using hf i hi

theorem unitaryFreeSource_isometry {n : ℕ} (U : QMatrix (n+1))
    (hU : U.conjTranspose * U = 1)
    (k : Fin n) (fixed : Fin n → ℂ × ℂ)
    (hf : ∀ i, i ≠ k → NonzeroRay (fixed i)) (s : ℂ × ℂ) (hs : NonzeroRay s) :
    ∃ c : ℝ, 0 < c ∧
      ((unitaryFreeSource U k fixed).map (freeEval s)).conjTranspose *
        (unitaryFreeSource U k fixed).map (freeEval s) = (c : ℂ) • 1 := by
  classical
  rw [unitaryFreeSource_eval]
  have hn : (fun x => boundaryProductState (fun i => pairState (if i=k then s else fixed i)) x Fin.elim0) ≠ 0 := by
    apply product_pairs_ne_zero
    intro i
    by_cases hi : i=k
    · simpa [hi] using hs
    · simpa [hi] using hf i hi
  obtain ⟨c, hc, hg⟩ := inputFromVector_scaled_isometry _ hn
  refine ⟨c, hc, ?_⟩
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (inputFromVector (fun x => boundaryProductState (fun i => pairState (if i=k then s else fixed i)) x Fin.elim0)).conjTranspose * (U.conjTranspose * U) * inputFromVector (fun x => boundaryProductState (fun i => pairState (if i=k then s else fixed i)) x Fin.elim0) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, hg]

/-- Unitary original-closure source version, allowing justified dagger or
ordered-port realizations without requiring a Circuit G presentation. -/
theorem actual_unitary_generic_inverse {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (R : Set (ℂ × ℂ)) (hnz : ∀ s ∈ R, NonzeroRay s)
    (hdist : ∀ v ∈ R, ∀ w ∈ R, v ≠ w → DistinctRays v w)
    (hR : ∀ s ∈ R, pairState s ∈ rectangularClosure G 0 1)
    (n : ℕ) (U : QMatrix (n+1))
    (hunitary : U.conjTranspose * U = 1) (hphysical : U ∈ rectangularClosure G (n+1) (n+1))
    (k : Fin n) (fixed : Fin n → ℂ × ℂ)
    (hfixed : ∀ i, i ≠ k → NonzeroRay (fixed i))
    (hprep : ∀ i, i ≠ k → pairState (fixed i) ∈ rectangularClosure G 0 1)
    (P : MvPolynomial (BoundaryVariables Bool n) ℂ) (d : Fin n → ℕ) (e : ℕ)
    (hPdegree : BoundaryHomogeneous n P d)
    (hPfree : ∀ a ∈ P.support, a (baseVariable n false) + a (baseVariable n true) = e)
    (hP : P ≠ 0) (hdet : (formalOutput n (unitaryFreeSource U k fixed)).det ≠ 0) :
    ∃ E : Fin n → ℂ × ℂ, (∀ i, E i ∈ canonicalEffectRays G) ∧
      ∃ B : Set (ℂ × ℂ), B.Finite ∧ B ⊆ R ∧ ∀ s ∈ R \ B,
        freeEval s (specializeBoundaries n P E) ≠ 0 ∧
        FullRankClosedBranch G n ((unitaryFreeSource U k fixed).map (freeEval s))
          (fun i => pairEffect (E i)) (fun i => pairEffect (rayPartner (E i))) ∧
        measureClosedToUnary n ((unitaryFreeSource U k fixed).map (freeEval s))
          (fun i => pairEffect (E i)) ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
        (measureClosedToUnary n ((unitaryFreeSource U k fixed).map (freeEval s))
          (fun i => pairEffect (E i)))⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  exact generic_inversion_with_free_input (originalRaySupply hfilter hcoh) (fun _ _ _ => rfl)
    R hnz hdist n (unitaryFreeSource U k fixed) 1 (unitaryFreeSource_homogeneous U k fixed)
    P (fun i => d i+2) (e+(1+1))
    (total_witness_output_homogeneous n _ P d hPdegree)
    (total_witness_free_homogeneous n _ 1 (unitaryFreeSource_homogeneous U k fixed) P e hPfree)
    (mul_ne_zero hP hdet)
    (fun s hs => unitaryFreeSource_available U hphysical k fixed hprep s (hR s hs))
    (fun s hs => unitaryFreeSource_isometry U hunitary k fixed hfixed s (hnz s hs))

/-- Pointwise form for density/entry-product arguments: sample the free input
only AFTER one common good boundary sequence and finite exception set exist. -/
theorem actual_unitary_generic_inverse_point {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (R : Set (ℂ × ℂ)) (hnz : ∀ s ∈ R, NonzeroRay s)
    (hdist : ∀ v ∈ R, ∀ w ∈ R, v ≠ w → DistinctRays v w)
    (hR : ∀ s ∈ R, pairState s ∈ rectangularClosure G 0 1)
    (hRinf : R.Infinite)
    (n : ℕ) (U : QMatrix (n+1))
    (hunitary : U.conjTranspose * U = 1) (hphysical : U ∈ rectangularClosure G (n+1) (n+1))
    (k : Fin n) (fixed : Fin n → ℂ × ℂ)
    (hfixed : ∀ i, i ≠ k → NonzeroRay (fixed i))
    (hprep : ∀ i, i ≠ k → pairState (fixed i) ∈ rectangularClosure G 0 1)
    (P : MvPolynomial (BoundaryVariables Bool n) ℂ) (d : Fin n → ℕ) (e : ℕ)
    (hPdegree : BoundaryHomogeneous n P d)
    (hPfree : ∀ a ∈ P.support, a (baseVariable n false) + a (baseVariable n true) = e)
    (hP : P ≠ 0) (hdet : (formalOutput n (unitaryFreeSource U k fixed)).det ≠ 0) :
    ∃ E : Fin n → ℂ × ℂ, ∃ s ∈ R, (∀ i, E i ∈ canonicalEffectRays G) ∧
      freeEval s (specializeBoundaries n P E) ≠ 0 ∧
      measureClosedToUnary n ((unitaryFreeSource U k fixed).map (freeEval s))
        (fun i => pairEffect (E i)) ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
      (measureClosedToUnary n ((unitaryFreeSource U k fixed).map (freeEval s))
        (fun i => pairEffect (E i)))⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  obtain ⟨E, hE, B, hB, _, hgood⟩ := actual_unitary_generic_inverse hfilter hcoh
    R hnz hdist hR n U hunitary hphysical k fixed hfixed hprep P d e hPdegree hPfree hP hdet
  obtain ⟨s, hs⟩ := (hRinf.sdiff hB).nonempty
  obtain ⟨hw, _, ht, hi⟩ := hgood s hs
  exact ⟨E, s, hs.1, hE, hw, ht, hi⟩

end AmplitudeNorm.CoherentMeasurementRecovery
