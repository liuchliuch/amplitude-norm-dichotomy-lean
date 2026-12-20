import AmplitudeNorm.CoherentMeasurementRecoveryCircuitRaySupplyPreparation

/-! Joint preparation selection keeps every output and the free input formal.
In particular the independence witness and determinant survive simultaneously. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentReversiblePencilRecovery
open MvPolynomial CoherentMeasurementRecovery ProjectiveGrid

 theorem select_joint_witness {σ : Type*} (S : Set (ℂ × ℂ)) (hS : S.Infinite)
    (hnz : ∀ v ∈ S, NonzeroRay v)
    (hdist : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → DistinctRays v w)
    (n : ℕ) (P D : MvPolynomial (BoundaryVariables σ n) ℂ)
    (p d : Fin n → ℕ) (hp : BoundaryHomogeneous n P p)
    (hd : BoundaryHomogeneous n D d) (hP : P ≠ 0) (hD : D ≠ 0) :
    ∃ E : Fin n → ℂ × ℂ, (∀ i, E i ∈ S) ∧
      specializeBoundaries n P E ≠ 0 ∧ specializeBoundaries n D E ≠ 0 := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, hP, hD⟩
  | succ n ih =>
    have hpc : ∀ a ∈ P.support, a (Sum.inl false) + a (Sum.inl true) = p 0 := by
      intro a ha
      simpa [boundaryVariable, BoundaryVariables, Fin.cases_zero] using hp a ha 0
    have hdc : ∀ a ∈ D.support, a (Sum.inl false) + a (Sum.inl true) = d 0 := by
      intro a ha
      simpa [boundaryVariable, BoundaryVariables, Fin.cases_zero] using hd a ha 0
    have hfP := finite_zero_specializePair S hnz hdist P (p 0) hpc hP
    have hfD := finite_zero_specializePair S hnz hdist D (d 0) hdc hD
    obtain ⟨v, hv⟩ := (hS.sdiff (hfP.union hfD)).nonempty
    have hPv : specializePair P v ≠ 0 := fun he => hv.2 (Or.inl ⟨hv.1, he⟩)
    have hDv : specializePair D v ≠ 0 := fun he => hv.2 (Or.inr ⟨hv.1, he⟩)
    obtain ⟨E,hE,hPE,hDE⟩ := ih (specializePair P v) (specializePair D v)
      (fun i => p i.succ) (fun i => d i.succ) (hp.specialize v) (hd.specialize v) hPv hDv
    refine ⟨Fin.cons v E, ?_, ?_, ?_⟩
    · intro i
      exact Fin.cases hv.1 hE i
    · simpa only [specializeBoundaries, Fin.cons_zero, Fin.cons_succ] using hPE
    · simpa only [specializeBoundaries, Fin.cons_zero, Fin.cons_succ] using hDE

/-- Actual preparable boundaries selected from the original hypotheses, without
selecting or measuring any of the remaining output variables. -/
theorem select_original_joint_witness {G : Library} {σ : Type*}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (n : ℕ) (P D : MvPolynomial (BoundaryVariables σ n) ℂ)
    (p d : Fin n → ℕ) (hp : BoundaryHomogeneous n P p)
    (hd : BoundaryHomogeneous n D d) (hP : P ≠ 0) (hD : D ≠ 0) :
    ∃ E : Fin n → ℂ × ℂ,
      (∀ i, E i ∈ canonicalPreparationRays G) ∧
      (∀ i, NonzeroRay (E i)) ∧
      (∀ i, pairState (E i) ∈ CoherentControl.rectangularClosure G 0 1) ∧
      specializeBoundaries n P E ≠ 0 ∧ specializeBoundaries n D E ≠ 0 := by
  obtain ⟨E,hE,hPE,hDE⟩ := select_joint_witness (canonicalPreparationRays G)
    (canonicalPreparationRays_infinite hfilter hcoh)
    (fun _ hs => canonicalPreparationRays_nonzero hs)
    (fun _ hs _ ht hne => canonicalPreparationRays_distinct hs ht hne)
    n P D p d hp hd hP hD
  exact ⟨E,hE,fun i => canonicalPreparationRays_nonzero (hE i),
    fun i => canonicalPreparationRays_available (hE i),hPE,hDE⟩

end AmplitudeNorm.CoherentReversiblePencilRecovery
