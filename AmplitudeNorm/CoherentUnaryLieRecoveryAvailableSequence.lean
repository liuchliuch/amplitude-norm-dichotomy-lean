import AmplitudeNorm.CoherentUnaryLieRecoverySpectralOrbit
import AmplitudeNorm.CoherentUnaryLieRecoveryCompactOrbit

/-! Normalized available representatives derived from the original filter and
coherence hypotheses, and their stability under actual reversible operations. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume

/-- A physical unary state and its ordinary two-coordinate representation. -/
def physicalStateVector (S : Matrix (Bits 1) (Bits 0) ℂ) : Fin 2 → ℂ :=
  fun i => S (unaryIndex i) Fin.elim0

@[simp] theorem unaryVectorState_physicalStateVector (S : Matrix (Bits 1) (Bits 0) ℂ) :
    unaryVectorState (physicalStateVector S) = S := by
  ext y x
  have hx : x = Fin.elim0 := Subsingleton.elim _ _
  simp [unaryVectorState,physicalStateVector,hx]

theorem physicalStateVector_ne_zero {S : Matrix (Bits 1) (Bits 0) ℂ} (hS : S ≠ 0) :
    physicalStateVector S ≠ 0 := by
  intro h
  have hh := congrArg unaryVectorState h
  apply hS
  rw [unaryVectorState_physicalStateVector] at hh
  exact hh.trans rfl

/-- The original assumptions already supply normalized nonzero physical
representatives of infinitely many pairwise different projective rays. -/
theorem filter_coherence_normalized_available_sequence {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence) :
    ∃ s : ℕ → Fin 2 → ℂ,
      (∀ n, ‖s n‖ = 1) ∧
      Pairwise (fun m n => s m 0 * s n 1 ≠ s n 0 * s m 1) ∧
      ∀ n, unaryVectorState (s n) ∈ CoherentControl.rectangularClosure G 0 1 := by
  obtain ⟨F,hd,hn,hcl⟩ := CoherentControl.filter_coherence_infinite_actual_dagger_rays hfilter hcoh
  let v : ℕ → Fin 2 → ℂ := fun n => physicalStateVector (F n).matrix
  have hv (n : ℕ) : v n ≠ 0 := physicalStateVector_ne_zero (hn n)
  let c : ℕ → ℂ := fun n => ((‖v n‖⁻¹ : ℝ) : ℂ)
  have hc (n : ℕ) : c n ≠ 0 := by
    dsimp [c]
    exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr (hv n))
  refine ⟨fun n => c n • v n,?_,?_,?_⟩
  · intro n
    rw [norm_smul]
    simp [c,Complex.norm_real,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv n))]
  · intro m n hmn he
    apply hd hmn
    have hh : v m 0 * v n 1 = v n 0 * v m 1 := by
      apply mul_left_cancel₀ (mul_ne_zero (hc m) (hc n))
      simp only [Pi.smul_apply,smul_eq_mul] at he
      linear_combination he
    simpa [v,physicalStateVector,unaryIndex,finTwoEquiv,CoherentControl.coordinates,
      ProjectiveGrid.DistinctRays] using hh
  · intro n
    have hh := CoherentControl.rectangular_smul
      (CoherentControl.rectangular_dagger_gadget_mem (F n)) (c n) (hc n)
    change c n • unaryVectorState (v n) ∈ _
    simpa [v] using hh

/-- Available limiting preparations are stable under every actual reversible
unary operation, with no mathematical coordinate changes added physically. -/
theorem available_vector_mulVec (G : Library) (U : UnaryMatrixˣ)
    (hU : U ∈ physicalUnaryGroup G) {v : Fin 2 → ℂ}
    (hv : unaryVectorState v ∈ CoherentControl.rectangularClosure G 0 1) :
    unaryVectorState ((U : UnaryMatrix) *ᵥ v) ∈ CoherentControl.rectangularClosure G 0 1 := by
  rw [← unaryVectorState_mul]
  exact CoherentControl.rectangular_mul hU.1 hv

end AmplitudeNorm.CoherentUnaryLieRecovery
