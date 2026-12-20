import AmplitudeNorm.CoherentReversiblePencilRecoveryNativeSelection
import AmplitudeNorm.CoherentReversiblePencilRecoveryRepresentatives
import AmplitudeNorm.CoherentReversiblePencilRecoveryOrdering

/-! The complete physical output of the nonconstant-pencil construction.
This is an output certificate, not a premise on the gate library. -/
noncomputable section
namespace AmplitudeNorm.CoherentReversiblePencilRecovery
open CoherentMeasurementRecovery CoherentControl CoherentPencilRecovery ProjectiveGrid

structure ReversiblePencilWitness (G : Library) {n : ℕ} (U : QMatrix n) where
  m : ℕ
  inputOrder : Fin (m+2) ≃ Fin n
  outputOrder : Fin (m+2) ≃ Fin n
  fixed : Fin m → ℂ × ℂ
  effects : Fin (m+1) → ℂ × ℂ
  fixed_available : ∀ i, pairState (fixed i) ∈ rectangularClosure G 0 1
  fixed_nonzero : ∀ i, NonzeroRay (fixed i)
  effects_available : ∀ i, effects i ∈ canonicalEffectRays G
  A₀ : QMatrix 1
  A₁ : QMatrix 1
  row₀ : Bits 1 × Bits 1
  row₁ : Bits 1 × Bits 1
  independent : coefficientWedge A₀ A₁ row₀ row₁ ≠ 0
  literal : ∀ s, branchAt (m+1) (orderedUnitary U inputOrder outputOrder) (Fin.last m)
    (Fin.snoc fixed (0,0)) effects s = s.1 • A₀+s.2 • A₁
  exceptions : Set (ℂ × ℂ)
  exceptions_finite : exceptions.Finite
  exceptions_preparable : exceptions ⊆ allPreparationRays G
  canonical_available : ∀ s ∈ allPreparationRays G \ exceptions,
    (s.1 • A₀+s.2 • A₁).det ≠ 0 ∧
    s.1 • A₀+s.2 • A₁ ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
    (s.1 • A₀+s.2 • A₁)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1

 theorem ReversiblePencilWitness.compile {G : Library} {n : ℕ} {U : QMatrix n}
    (P : ReversiblePencilWitness G U) (s : ℂ × ℂ) (hs : NonzeroRay s)
    (hprep : pairState s ∈ rectangularClosure G 0 1)
    (havoid : ∀ w ∈ P.exceptions, s.1*w.2 ≠ w.1*s.2) :
    (s.1 • P.A₀+s.2 • P.A₁).det ≠ 0 ∧
    s.1 • P.A₀+s.2 • P.A₁ ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
    (s.1 • P.A₀+s.2 • P.A₁)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 :=
  compile_arbitrary_representative P.A₀ P.A₁ P.exceptions P.canonical_available s hs hprep havoid

 theorem ReversiblePencilWitness.group_mem {G : Library} {n : ℕ} {U : QMatrix n}
    (P : ReversiblePencilWitness G U) (s : ℂ × ℂ) (hs : NonzeroRay s)
    (hprep : pairState s ∈ rectangularClosure G 0 1)
    (havoid : ∀ w ∈ P.exceptions, s.1*w.2 ≠ w.1*s.2) :
    ∃ u : CoherentUnaryLieResume.UnaryMatrixˣ,
      u ∈ CoherentUnaryLieRecovery.physicalUnaryGroup G ∧
      (u : CoherentUnaryLieResume.UnaryMatrix) = CompactUnary.finUnary (s.1 • P.A₀+s.2 • P.A₁) := by
  obtain ⟨hd,ht,hi⟩ := P.compile s hs hprep havoid
  exact CoherentControlRecovery.physical_group_of_unary_inverse _ hd ht hi

 theorem ReversiblePencilWitness.projectively_injective {G : Library} {n : ℕ} {U : QMatrix n}
    (P : ReversiblePencilWitness G U) {s t : ℂ × ℂ} {c : ℂ}
    (he : s.1 • P.A₀+s.2 • P.A₁ = c • (t.1 • P.A₀+t.2 • P.A₁)) :
    s.1=c*t.1 ∧ s.2=c*t.2 :=
  coefficientWedge_projective_injective P.A₀ P.A₁ P.row₀ P.row₁ P.independent he

end AmplitudeNorm.CoherentReversiblePencilRecovery
