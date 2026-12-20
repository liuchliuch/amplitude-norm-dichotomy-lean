import AmplitudeNorm.CoherentUnaryLieRecoveryGeneralPencil
import AmplitudeNorm.CoherentReversiblePencilRecoveryRepresentatives

/-! Thin exact adapter from canonical circuit compiler output to the general
physical unary pencil API. Original input coordinates and all preparation rays
are retained; neither coefficient is required to be invertible. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume CoherentControlRecovery CompactUnary
open CoherentReversiblePencilRecovery CoherentMeasurementRecovery

theorem independent_finUnary_of_coefficientWedge (A B : QMatrix 1)
    (z w : Bits 1 × Bits 1) (hw : coefficientWedge A B z w ≠ 0) :
    IndependentPencil (finUnary A) (finUnary B) := by
  intro a b he
  have hh := congrArg unaryToPhysical he
  change unaryToPhysical (finUnary (a • A + b • B)) = unaryToPhysical 0 at hh
  rw [unaryToPhysical_finUnary,map_zero] at hh
  exact coefficientWedge_nonzero_independent A B z w hw hh

def exceptionalVectors (B : Set (ℂ × ℂ)) : Set (Fin 2 → ℂ) :=
  (fun s : ℂ × ℂ => ![s.1,s.2]) '' B

theorem exceptionalVectors_finite {B : Set (ℂ × ℂ)} (hB : B.Finite) :
    (exceptionalVectors B).Finite := hB.image _

theorem exceptionalVectors_nonzero {G : Library} {B : Set (ℂ × ℂ)}
    (hB : B ⊆ allPreparationRays G) : ∀ w ∈ exceptionalVectors B, w ≠ 0 := by
  rintro w ⟨s,hs,rfl⟩ hz
  have hn := canonicalPair_nonzero (hB hs).1
  have h0 := congrFun hz 0
  have h1 := congrFun hz 1
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Pi.zero_apply] at h0 h1
  exact hn.elim (fun h => h h0) (fun h => h h1)

theorem compiler_adapter {G : Library} (A B : QMatrix 1) (E : Set (ℂ × ℂ))
    (hgood : ∀ s ∈ allPreparationRays G \ E,
      (s.1 • A+s.2 • B).det ≠ 0 ∧
      s.1 • A+s.2 • B ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
      (s.1 • A+s.2 • B)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1) :
    GeneralAvailablePencilCompiler G (finUnary A) (finUnary B) (exceptionalVectors E) := by
  intro t ht hprep havoid
  have htn : ProjectiveGrid.NonzeroRay (t 0,t 1) := by
    by_contra h
    simp only [ProjectiveGrid.NonzeroRay,not_or,not_not] at h
    apply ht
    ext i; fin_cases i <;> simp [h.1,h.2]
  have hstate : pairState (t 0,t 1) = unaryVectorState t := by
    ext y x
    change (if y 0 then t 1 else t 0) = t (finTwoEquiv.symm (y 0))
    cases y 0 <;> rfl
  have hav : ∀ w ∈ E, t 0 * w.2 ≠ w.1 * t 1 := by
    intro w hw
    exact havoid ![w.1,w.2] ⟨w,hw,rfl⟩
  obtain ⟨hd,hM,hI⟩ := compile_arbitrary_representative A B E hgood (t 0,t 1) htn
    (by rwa [hstate]) hav
  obtain ⟨u,hu,he⟩ := physical_group_of_unary_inverse _ hd hM hI
  exact ⟨u,hu,he⟩

/-- All data required by general unary Lie assembly, directly from a fixed
coefficient wedge and the actual canonical preparation compiler output. -/
theorem compiler_data_of_canonical_output {G : Library} (A B : QMatrix 1)
    (z w : Bits 1 × Bits 1) (hw : coefficientWedge A B z w ≠ 0)
    (E : Set (ℂ × ℂ)) (hE : E.Finite) (hER : E ⊆ allPreparationRays G)
    (hgood : ∀ s ∈ allPreparationRays G \ E,
      (s.1 • A+s.2 • B).det ≠ 0 ∧
      s.1 • A+s.2 • B ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
      (s.1 • A+s.2 • B)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1) :
    IndependentPencil (finUnary A) (finUnary B) ∧
      (exceptionalVectors E).Finite ∧
      (∀ w ∈ exceptionalVectors E, w ≠ 0) ∧
      GeneralAvailablePencilCompiler G (finUnary A) (finUnary B) (exceptionalVectors E) :=
  ⟨independent_finUnary_of_coefficientWedge A B z w hw,exceptionalVectors_finite hE,
    exceptionalVectors_nonzero hER,compiler_adapter A B E hgood⟩

end AmplitudeNorm.CoherentUnaryLieRecovery
