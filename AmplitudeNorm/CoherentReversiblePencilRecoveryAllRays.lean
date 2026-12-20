import AmplitudeNorm.CoherentReversiblePencilRecoveryEndpoint
import AmplitudeNorm.CoherentControlRecoveryMonomialFramePhysical

/-! Generic free-input domain and the full set of canonical preparable rays. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentReversiblePencilRecovery
open MvPolynomial CoherentMeasurementRecovery CoherentControl ProjectiveGrid

def allPreparationRays (G : Library) : Set (ℂ × ℂ) :=
  {s | CanonicalPair s ∧ pairState s ∈ rectangularClosure G 0 1}

theorem canonicalPreparationRays_subset_all (G : Library) :
    canonicalPreparationRays G ⊆ allPreparationRays G := by
  intro s hs
  refine ⟨?_,canonicalPreparationRays_available hs⟩
  obtain ⟨v,hv,rfl⟩ := hs
  exact canonicalPair_conjugate hv.1

theorem allPreparationRays_infinite {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence) :
    (allPreparationRays G).Infinite :=
  (canonicalPreparationRays_infinite hfilter hcoh).mono (canonicalPreparationRays_subset_all G)

 theorem reversible_pencil_of_witness {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (R : Set (ℂ × ℂ)) (hnz : ∀ s ∈ R, NonzeroRay s)
    (hdist : ∀ v ∈ R, ∀ w ∈ R, v ≠ w → DistinctRays v w)
    (hR : ∀ s ∈ R, pairState s ∈ rectangularClosure G 0 1) (hRinf : R.Infinite)
    (n : ℕ) (U : QMatrix (n+1))
    (hunitary : U.conjTranspose * U = 1)
    (hphysical : U ∈ rectangularClosure G (n+1) (n+1))
    (k : Fin n) (fixed : Fin n → ℂ × ℂ)
    (hfixed : ∀ i, i ≠ k → NonzeroRay (fixed i))
    (hprep : ∀ i, i ≠ k → pairState (fixed i) ∈ rectangularClosure G 0 1)
    (P : MvPolynomial (BoundaryVariables Bool n) ℂ) (d : Fin n → ℕ)
    (hPdegree : BoundaryHomogeneous n P d)
    (hPfree : ∀ a ∈ P.support, a (baseVariable n false) + a (baseVariable n true) = 0)
    (hP : P ≠ 0) (hdet : (formalOutput n (unitaryFreeSource U k fixed)).det ≠ 0)
    (z w : Bits 1 × Bits 1)
    (hW : ∀ E s, freeEval s (specializeBoundaries n P E) =
      coefficientWedge (branchAt n U k fixed E (1,0)) (branchAt n U k fixed E (0,1)) z w) :
    ∃ E : Fin n → ℂ × ℂ, (∀ i, E i ∈ canonicalEffectRays G) ∧
      ∃ A₀ A₁ : QMatrix 1,
        A₀ = branchAt n U k fixed E (1,0) ∧ A₁ = branchAt n U k fixed E (0,1) ∧
        coefficientWedge A₀ A₁ z w ≠ 0 ∧
        (∀ s, branchAt n U k fixed E s = s.1 • A₀ + s.2 • A₁) ∧
        ∃ B : Set (ℂ × ℂ), B.Finite ∧ B ⊆ R ∧
          ∀ s ∈ R \ B,
            (s.1 • A₀ + s.2 • A₁).det ≠ 0 ∧
            s.1 • A₀ + s.2 • A₁ ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
            (s.1 • A₀ + s.2 • A₁)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  obtain ⟨E,hE,B,hB,hBR,hgood⟩ := actual_unitary_generic_inverse hfilter hcoh
    R hnz hdist hR
    n U hunitary hphysical k fixed hfixed hprep P d 0 hPdegree hPfree hP hdet
  obtain ⟨s,hs⟩ := (hRinf.sdiff hB).nonempty
  have hw := (hgood s hs).1
  rw [hW] at hw
  refine ⟨E,hE,branchAt n U k fixed E (1,0),branchAt n U k fixed E (0,1),rfl,rfl,
    hw,?_,B,hB,hBR,?_⟩
  · exact fun t => measured_source_linear n U k fixed (fun i => pairEffect (E i)) t
  · intro t ht
    have h := (hgood t ht).2.2
    have hd := fullRankClosedBranch_det_ne_zero n _ _ _ (hgood t ht).2.1
    simpa only [branchAt, ← measured_source_linear] using And.intro hd h


 theorem all_preparable_reversible_pencil_of_witness {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (n : ℕ) (U : QMatrix (n+1))
    (hunitary : U.conjTranspose * U = 1)
    (hphysical : U ∈ rectangularClosure G (n+1) (n+1))
    (k : Fin n) (fixed : Fin n → ℂ × ℂ)
    (hfixed : ∀ i, i ≠ k → NonzeroRay (fixed i))
    (hprep : ∀ i, i ≠ k → pairState (fixed i) ∈ rectangularClosure G 0 1)
    (P : MvPolynomial (BoundaryVariables Bool n) ℂ) (d : Fin n → ℕ)
    (hPdegree : BoundaryHomogeneous n P d)
    (hPfree : ∀ a ∈ P.support, a (baseVariable n false) + a (baseVariable n true) = 0)
    (hP : P ≠ 0) (hdet : (formalOutput n (unitaryFreeSource U k fixed)).det ≠ 0)
    (z w : Bits 1 × Bits 1)
    (hW : ∀ E s, freeEval s (specializeBoundaries n P E) =
      coefficientWedge (branchAt n U k fixed E (1,0)) (branchAt n U k fixed E (0,1)) z w) :
    ∃ E : Fin n → ℂ × ℂ, (∀ i, E i ∈ canonicalEffectRays G) ∧
      ∃ A₀ A₁ : QMatrix 1,
        A₀ = branchAt n U k fixed E (1,0) ∧ A₁ = branchAt n U k fixed E (0,1) ∧
        coefficientWedge A₀ A₁ z w ≠ 0 ∧
        (∀ s, branchAt n U k fixed E s = s.1 • A₀ + s.2 • A₁) ∧
        ∃ B : Set (ℂ × ℂ), B.Finite ∧ B ⊆ allPreparationRays G ∧
          ∀ s ∈ allPreparationRays G \ B,
            (s.1 • A₀ + s.2 • A₁).det ≠ 0 ∧
            s.1 • A₀ + s.2 • A₁ ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
            (s.1 • A₀ + s.2 • A₁)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  exact reversible_pencil_of_witness hfilter hcoh (allPreparationRays G)
    (fun _ hs => canonicalPair_nonzero hs.1)
    (fun _ hs _ ht hne => canonicalPair_distinct hs.1 ht.1 hne)
    (fun _ hs => hs.2) (allPreparationRays_infinite hfilter hcoh)
    n U hunitary hphysical k fixed hfixed hprep P d hPdegree hPfree hP hdet z w hW

end AmplitudeNorm.CoherentReversiblePencilRecovery
