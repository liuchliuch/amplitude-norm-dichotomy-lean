import AmplitudeNorm.CoherentReversiblePencilRecoveryInputs

/-! Variable-relabeling adapter for actual input selection. The native tensor
may use any finite port names; only the input coordinate identities matter. -/
noncomputable section
namespace AmplitudeNorm.CoherentReversiblePencilRecovery
open MvPolynomial CoherentMeasurementRecovery

 theorem boundaryHomogeneous_rename {σ τ : Type*} (n : ℕ)
    (f : τ → BoundaryVariables σ n) (hf : Function.Injective f)
    (x : Fin n → Bool → τ)
    (hx : ∀ i b, f (x i b) = boundaryVariable n i b)
    (P : MvPolynomial τ ℂ) (d : Fin n → ℕ)
    (hP : ∀ a ∈ P.support, ∀ i, a (x i false) + a (x i true) = d i) :
    BoundaryHomogeneous n (rename f P) d := by
  classical
  intro a ha i
  rw [support_rename_of_injective hf] at ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  rw [← hx i false, ← hx i true,
    Finsupp.mapDomain_apply_of_injective hf, Finsupp.mapDomain_apply_of_injective hf]
  exact hP b hb i

 theorem select_original_renamed_joint_witness {G : Library} {σ τ : Type*}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (n : ℕ) (f : τ → BoundaryVariables σ n) (hf : Function.Injective f)
    (x : Fin n → Bool → τ) (hx : ∀ i b, f (x i b) = boundaryVariable n i b)
    (P D : MvPolynomial τ ℂ) (p d : Fin n → ℕ)
    (hp : ∀ a ∈ P.support, ∀ i, a (x i false) + a (x i true) = p i)
    (hd : ∀ a ∈ D.support, ∀ i, a (x i false) + a (x i true) = d i)
    (hP : P ≠ 0) (hD : D ≠ 0) :
    ∃ E : Fin n → ℂ × ℂ,
      (∀ i, E i ∈ canonicalPreparationRays G) ∧
      (∀ i, ProjectiveGrid.NonzeroRay (E i)) ∧
      (∀ i, pairState (E i) ∈ CoherentControl.rectangularClosure G 0 1) ∧
      specializeBoundaries n (rename f P) E ≠ 0 ∧
      specializeBoundaries n (rename f D) E ≠ 0 := by
  apply select_original_joint_witness hfilter hcoh n (rename f P) (rename f D) p d
    (boundaryHomogeneous_rename n f hf x hx P p hp)
    (boundaryHomogeneous_rename n f hf x hx D d hd)
  · exact fun he => hP ((rename_injective f hf) (by simpa using he))
  · exact fun he => hD ((rename_injective f hf) (by simpa using he))

/-- Fixing all prepared inputs preserves the degree of any pair of remaining
variables, including an output effect pair or the one free input pair. -/
theorem specializeBoundaries_preserves_pair_degree {σ : Type*}
    (n : ℕ) (P : MvPolynomial (BoundaryVariables σ n) ℂ) (d : Fin n → ℕ)
    (hh : BoundaryHomogeneous n P d) (x y : σ) (e : ℕ)
    (he : ∀ a ∈ P.support, a (baseVariable n x) + a (baseVariable n y) = e)
    (E : Fin n → ℂ × ℂ) :
    ∀ a ∈ (specializeBoundaries n P E).support, a x + a y = e := by
  induction n with
  | zero => exact he
  | succ n ih =>
    apply ih (specializePair P (E 0)) (fun i => d i.succ) (hh.specialize (E 0))
    intro a ha
    exact specializePair_preserves_pair_degree P (d 0)
      (fun a ha => by simpa [boundaryVariable, BoundaryVariables, Fin.cases_zero] using hh a ha 0)
      (baseVariable n x) (baseVariable n y) e he (E 0) a ha

end AmplitudeNorm.CoherentReversiblePencilRecovery
