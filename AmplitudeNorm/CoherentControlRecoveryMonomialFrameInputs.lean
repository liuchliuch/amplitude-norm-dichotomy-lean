import AmplitudeNorm.CoherentControlRecoveryMonomialFrameGenericInverse
import AmplitudeNorm.CoherentReversiblePencilRecoveryDegrees
import AmplitudeNorm.CoherentMeasurementRecoveryCircuitCoordinates

/-! Split literal mixed port coordinates into physical preparations and still
symbolic output effects. No free-input coordinate is required. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open MvPolynomial CoherentMeasurementRecovery CoherentReversiblePencilRecovery

 def inputFirstCoordinates (n : ℕ) :
    ((Fin n ⊕ Fin n) × Bool) → BoundaryVariables (Fin n × Bool) n
  | (.inl i,b) => baseVariable n (i,b)
  | (.inr i,b) => boundaryVariable n i b

theorem inputFirstCoordinates_injective (n : ℕ) :
    Function.Injective (inputFirstCoordinates n) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have h := congrArg (boundaryCoordinates (Fin n × Bool) n) he
  rcases i with i | i <;> rcases j with j | j
  · simpa [inputFirstCoordinates] using h
  · simp [inputFirstCoordinates] at h
  · simp [inputFirstCoordinates] at h
  · simpa [inputFirstCoordinates] using h

/-- Joint selection of ALL original input pairs; every output variable remains
formal. P may be an entry-product witness in a mathematical unary frame. -/
theorem select_all_input_pairs {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (n : ℕ) (P D : MvPolynomial ((Fin n ⊕ Fin n) × Bool) ℂ)
    (hp : ∀ a ∈ P.support, ∀ i : Fin n, a (.inr i,false)+a (.inr i,true)=2)
    (hd : ∀ a ∈ D.support, ∀ i : Fin n, a (.inr i,false)+a (.inr i,true)=2)
    (hP : P ≠ 0) (hD : D ≠ 0) :
    ∃ v : Fin n → ℂ × ℂ,
      (∀ i, v i ∈ canonicalPreparationRays G) ∧
      (∀ i, ProjectiveGrid.NonzeroRay (v i)) ∧
      (∀ i, pairState (v i) ∈ CoherentControl.rectangularClosure G 0 1) ∧
      specializeBoundaries n (rename (inputFirstCoordinates n) P) v ≠ 0 ∧
      specializeBoundaries n (rename (inputFirstCoordinates n) D) v ≠ 0 := by
  exact select_original_renamed_joint_witness hfilter hcoh n
    (inputFirstCoordinates n) (inputFirstCoordinates_injective n)
    (fun i b => (.inr i,b)) (fun _ _ => rfl) P D (fun _ => 2) (fun _ => 2) hp hd hP hD

def outputCoordinates (n : ℕ) : (Fin n × Bool) → BoundaryVariables Bool n :=
  fun p => boundaryVariable n p.1 p.2

theorem outputCoordinates_injective (n : ℕ) : Function.Injective (outputCoordinates n) := by
  intro p q h
  have he := congrArg (boundaryCoordinates Bool n) h
  simpa [outputCoordinates] using he

theorem outputCoordinates_excludes_base (n : ℕ) (b : Bool) :
    baseVariable n b ∉ Set.range (outputCoordinates n) := by
  rintro ⟨p,hp⟩
  have h := congrArg (boundaryCoordinates Bool n) hp
  simp [outputCoordinates] at h

def fixedInputResidual (n : ℕ) (P : MvPolynomial ((Fin n ⊕ Fin n) × Bool) ℂ)
    (v : Fin n → ℂ × ℂ) : MvPolynomial (BoundaryVariables Bool n) ℂ :=
  rename (outputCoordinates n) (specializeBoundaries n (rename (inputFirstCoordinates n) P) v)

theorem fixedInputResidual_ne_zero (n : ℕ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Bool) ℂ) (v : Fin n → ℂ × ℂ)
    (h : specializeBoundaries n (rename (inputFirstCoordinates n) P) v ≠ 0) :
    fixedInputResidual n P v ≠ 0 := by
  intro hz
  exact h ((rename_injective _ (outputCoordinates_injective n)) (by simpa [fixedInputResidual] using hz))

theorem fixedInputResidual_degrees (n : ℕ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Bool) ℂ)
    (hp : ∀ a ∈ P.support, ∀ i, a (i,false)+a (i,true)=2) (v : Fin n → ℂ × ℂ) :
    BoundaryHomogeneous n (fixedInputResidual n P v) (fun _ => 2) ∧
      (∀ a ∈ (fixedInputResidual n P v).support,
        a (baseVariable n false)+a (baseVariable n true)=0) := by
  have hh := boundaryHomogeneous_rename n _ (inputFirstCoordinates_injective n)
    (fun i b => (.inr i,b)) (fun _ _ => rfl) P (fun _ => 2)
    (fun a ha i => hp a ha (.inr i))
  have ho : ∀ a ∈ (specializeBoundaries n (rename (inputFirstCoordinates n) P) v).support,
      ∀ i : Fin n, a (i,false)+a (i,true)=2 := by
    intro a ha i
    apply specializeBoundaries_preserves_pair_degree n _ _ hh (i,false) (i,true) 2 _ v a ha
    simpa only [inputFirstCoordinates] using rename_pair_degree (inputFirstCoordinates n)
      (inputFirstCoordinates_injective n) P (.inl i,false) (.inl i,true) 2
      (fun a ha => hp a ha (.inl i))
  constructor
  · exact boundaryHomogeneous_rename n _ (outputCoordinates_injective n)
      (fun i b => (i,b)) (fun _ _ => rfl) _ (fun _ => 2) ho
  · intro a ha
    classical
    change a ∈ (rename (outputCoordinates n) _).support at ha
    rw [support_rename_of_injective (outputCoordinates_injective n)] at ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    rw [Finsupp.mapDomain_of_notMem_range _ _ (outputCoordinates_excludes_base n false),
      Finsupp.mapDomain_of_notMem_range _ _ (outputCoordinates_excludes_base n true)]
    rfl

end AmplitudeNorm.CoherentControlRecovery
