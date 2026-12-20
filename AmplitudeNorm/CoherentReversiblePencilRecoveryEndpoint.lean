import AmplitudeNorm.CoherentReversiblePencilRecoveryLinear
import AmplitudeNorm.CoherentMeasurementRecoveryCircuitRaySupplyPreparation

/-! Extraction of one fixed literal pencil from the generic inverse theorem.
The remaining upstream interface is the identification of the original native
independence polynomial with the displayed coefficient wedge. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentReversiblePencilRecovery
open MvPolynomial CoherentMeasurementRecovery CoherentControl ProjectiveGrid

 def branchAt (n : ℕ) (U : QMatrix (n+1)) (k : Fin n)
    (fixed E : Fin n → ℂ × ℂ) (s : ℂ × ℂ) : QMatrix 1 :=
  measureClosedToUnary n ((unitaryFreeSource U k fixed).map (freeEval s))
    (fun i => pairEffect (E i))

 def coefficientWedge (A B : QMatrix 1) (z w : Bits 1 × Bits 1) : ℂ :=
  A z.1 z.2 * B w.1 w.2 - B z.1 z.2 * A w.1 w.2

 theorem coefficientWedge_nonzero_independent (A B : QMatrix 1)
    (z w : Bits 1 × Bits 1) (h : coefficientWedge A B z w ≠ 0)
    {a b : ℂ} (he : a • A + b • B = 0) : a = 0 ∧ b = 0 := by
  have hz := congrFun (congrFun he z.1) z.2
  have hw := congrFun (congrFun he w.1) w.2
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hz hw
  have ha : a * coefficientWedge A B z w = 0 := by
    unfold coefficientWedge
    linear_combination B w.1 w.2 * hz - B z.1 z.2 * hw
  have hb : b * coefficientWedge A B z w = 0 := by
    unfold coefficientWedge
    linear_combination A z.1 z.2 * hw - A w.1 w.2 * hz
  exact ⟨(mul_eq_zero.mp ha).resolve_right h,(mul_eq_zero.mp hb).resolve_right h⟩

 theorem coefficientWedge_projective_injective (A B : QMatrix 1)
    (z w : Bits 1 × Bits 1) (h : coefficientWedge A B z w ≠ 0)
    {s t : ℂ × ℂ} {c : ℂ}
    (he : s.1 • A + s.2 • B = c • (t.1 • A + t.2 • B)) :
    s.1 = c*t.1 ∧ s.2 = c*t.2 := by
  have hh : (s.1-c*t.1) • A + (s.2-c*t.2) • B = 0 := by
    linear_combination (norm := module) he
  obtain ⟨h0,h1⟩ := coefficientWedge_nonzero_independent A B z w h hh
  exact ⟨sub_eq_zero.mp h0,sub_eq_zero.mp h1⟩

 theorem fullRankClosedBranch_det_ne_zero {G : Library} (n : ℕ)
    (T : Matrix (Bits (n+1)) (Bits 1) ℂ) (E F : Fin n → UnaryEffect)
    (h : FullRankClosedBranch G n T E F) : (measureClosedToUnary n T E).det ≠ 0 := by
  induction n with
  | zero =>
    change (T.conjTranspose*T).det ≠ 0 at h
    rw [Matrix.det_mul] at h
    exact right_ne_zero_of_mul h
  | succ n ih =>
    exact ih (measureMatrix T (E 0)) (fun i => E i.succ) (fun i => F i.succ)
      h.2.2.2.2.2.2.2

 theorem original_reversible_pencil_of_witness {G : Library}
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
        ∃ B : Set (ℂ × ℂ), B.Finite ∧ B ⊆ canonicalPreparationRays G ∧
          ∀ s ∈ canonicalPreparationRays G \ B,
            (s.1 • A₀ + s.2 • A₁).det ≠ 0 ∧
            s.1 • A₀ + s.2 • A₁ ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
            (s.1 • A₀ + s.2 • A₁)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  obtain ⟨E,hE,B,hB,hBR,hgood⟩ := actual_unitary_generic_inverse hfilter hcoh
    (canonicalPreparationRays G) (fun _ hs => canonicalPreparationRays_nonzero hs)
    (fun _ hs _ ht hne => canonicalPreparationRays_distinct hs ht hne)
    (fun _ hs => canonicalPreparationRays_available hs)
    n U hunitary hphysical k fixed hfixed hprep P d 0 hPdegree hPfree hP hdet
  obtain ⟨s,hs⟩ := ((canonicalPreparationRays_infinite hfilter hcoh).sdiff hB).nonempty
  have hw := (hgood s hs).1
  rw [hW] at hw
  refine ⟨E,hE,branchAt n U k fixed E (1,0),branchAt n U k fixed E (0,1),rfl,rfl,
    hw,?_,B,hB,hBR,?_⟩
  · exact fun t => measured_source_linear n U k fixed (fun i => pairEffect (E i)) t
  · intro t ht
    have h := (hgood t ht).2.2
    have hd := fullRankClosedBranch_det_ne_zero n _ _ _ (hgood t ht).2.1
    simpa only [branchAt, ← measured_source_linear] using And.intro hd h

end AmplitudeNorm.CoherentReversiblePencilRecovery
