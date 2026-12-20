import AmplitudeNorm.CoherentMeasurementRecoveryRegroup

/-! Automatic recursive elimination of homogeneous boundary pairs. The
remaining-variable type σ, including the free input, is never evaluated. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial

/-- A sequence of homogeneous boundary pairs followed by untouched variables. -/
@[reducible] def BoundaryVariables (σ : Type*) : ℕ → Type _
  | 0 => σ
  | n+1 => Bool ⊕ BoundaryVariables σ n

/-- Coordinates of the ith still-symbolic pair. -/
def boundaryVariable {σ : Type*} : (n : ℕ) → Fin n → Bool → BoundaryVariables σ n
  | 0, i, _ => Fin.elim0 i
  | n+1, i, b => Fin.cases (Sum.inl b) (fun j => Sum.inr (boundaryVariable n j b)) i

/-- Literal multihomogeneity in every still-symbolic measurement pair. -/
def BoundaryHomogeneous {σ : Type*} (n : ℕ)
    (P : MvPolynomial (BoundaryVariables σ n) ℂ) (d : Fin n → ℕ) : Prop :=
  ∀ a ∈ P.support, ∀ i, a (boundaryVariable n i false) + a (boundaryVariable n i true) = d i

/-- Evaluate only the n boundary pairs, in order. -/
def specializeBoundaries {σ : Type*} : (n : ℕ) →
    MvPolynomial (BoundaryVariables σ n) ℂ → (Fin n → ℂ × ℂ) → MvPolynomial σ ℂ
  | 0, P, _ => P
  | n+1, P, E => specializeBoundaries n (specializePair P (E 0)) (fun i => E i.succ)

/-- Current-pair specialization is a ring homomorphism, so the total witness
P*detT updates by exactly the same substitution as its two factors. -/
def specializePairHom {σ : Type*} (v : ℂ × ℂ) :
    MvPolynomial (Bool ⊕ σ) ℂ →+* MvPolynomial σ ℂ :=
  (eval₂Hom (RingHom.id _) (fun b => C (if b then v.2 else v.1))).comp
    (sumAlgEquiv ℂ Bool σ).toRingEquiv.toRingHom

theorem specializePairHom_apply {σ : Type*}
    (v : ℂ × ℂ) (P : MvPolynomial (Bool ⊕ σ) ℂ) :
    specializePairHom v P = specializePair P v := rfl

theorem specializePair_mul {σ : Type*}
    (P Q : MvPolynomial (Bool ⊕ σ) ℂ) (v : ℂ × ℂ) :
    specializePair (P*Q) v = specializePair P v * specializePair Q v :=
  (specializePairHom v).map_mul P Q

/-- All other homogeneous degrees survive an arbitrary current-pair choice. -/
theorem BoundaryHomogeneous.specialize {σ : Type*} {n : ℕ}
    {P : MvPolynomial (BoundaryVariables σ (n+1)) ℂ} {d : Fin (n+1) → ℕ}
    (hh : BoundaryHomogeneous (n+1) P d) (v : ℂ × ℂ) :
    BoundaryHomogeneous n (specializePair P v) (fun i => d i.succ) := by
  intro a ha i
  exact specializePair_preserves_pair_degree (σ := BoundaryVariables σ n) P (d 0)
    (fun a ha => by simpa [boundaryVariable, BoundaryVariables, Fin.cases_zero, Fin.cases_succ] using hh a ha 0)
    (boundaryVariable (σ := σ) n i false) (boundaryVariable (σ := σ) n i true) (d i.succ)
    (fun a ha => by simpa [boundaryVariable, BoundaryVariables, Fin.cases_zero, Fin.cases_succ] using hh a ha i.succ) v a ha

/-- An original nonzero multihomogeneous polynomial automatically yields a
sequence of available ray choices with NONZERO polynomial residual in σ.
No certificate tree or preselected sequence is assumed. -/
theorem select_original_witness {σ : Type*} (S : Set (ℂ × ℂ)) (hS : S.Infinite)
    (hnz : ∀ v ∈ S, ProjectiveGrid.NonzeroRay v)
    (hdist : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ProjectiveGrid.DistinctRays v w)
    (n : ℕ) (P : MvPolynomial (BoundaryVariables σ n) ℂ) (d : Fin n → ℕ)
    (hh : BoundaryHomogeneous n P d) (hP : P ≠ 0) :
    ∃ E : Fin n → ℂ × ℂ, (∀ i, E i ∈ S) ∧ specializeBoundaries n P E ≠ 0 := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, hP⟩
  | succ n ih =>
    have hc : ∀ a ∈ P.support, a (Sum.inl false) + a (Sum.inl true) = d 0 := by
      intro a ha
      simpa [boundaryVariable, BoundaryVariables, Fin.cases_zero, Fin.cases_succ] using hh a ha 0
    have hf := finite_zero_specializePair S hnz hdist P (d 0) hc hP
    obtain ⟨v, hv⟩ := (hS.sdiff hf).nonempty
    have hp : specializePair P v ≠ 0 := fun h => hv.2 ⟨hv.1, h⟩
    obtain ⟨E, hE, hres⟩ := ih (specializePair P v) (fun i => d i.succ)
      (hh.specialize v) hp
    refine ⟨Fin.cons v E, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hv.1
      · exact hE j
    · simpa only [specializeBoundaries, Fin.cons_zero, Fin.cons_succ] using hres

end AmplitudeNorm.CoherentMeasurementRecovery
