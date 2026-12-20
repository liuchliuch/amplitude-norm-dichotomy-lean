import AmplitudeNorm.CoherentUnaryLieRecoveryCompactOrbit
import AmplitudeNorm.CoherentMeasurementRecoveryCircuitSource

/-! Actual unary preparations in a semantic invertible coordinate frame. -/
noncomputable section
namespace AmplitudeNorm.CoherentRealFrameRecovery
open Matrix CoherentUnaryLieResume CoherentUnaryLieRecovery CoherentMeasurementRecovery
open CoherentControl RealComplexControlIntegration
open scoped Topology

def framedPreparations (G : Library) (C : UnaryMatrixˣ) : Set (Fin 2 → ℂ) :=
  {v | pairState (((C : UnaryMatrix).mulVec v) 0, ((C : UnaryMatrix).mulVec v) 1) ∈ rectangularClosure G 0 1}

theorem pairState_eq_unaryVectorState (v : Fin 2 → ℂ) :
    pairState (v 0,v 1) = unaryVectorState v := by
  ext y x
  simp only [pairState, unaryVectorState, unaryIndex, Equiv.coe_fn_symm_mk]
  cases hy : y 0 <;> rfl

theorem framedPreparations_iff (G : Library) (C : UnaryMatrixˣ) (v : Fin 2 → ℂ) :
    v ∈ framedPreparations G C ↔ unaryVectorState ((C : UnaryMatrix).mulVec v) ∈ rectangularClosure G 0 1 := by
  unfold framedPreparations
  simp only [Set.mem_setOf_eq, pairState_eq_unaryVectorState]

theorem rectangular_state_zero (G : Library) :
    (0 : Matrix (Bits 1) (Bits 0) ℂ) ∈ rectangularClosure G 0 1 := by
  let S := unaryVectorState ![1,0]
  have hs : S ∈ rectangularClosure G 0 1 := unaryVectorState_basis_mem G
  have ht : Filter.Tendsto (fun c : ℂ => c • S) (𝓝[≠] 0) (𝓝 ((0 : ℂ) • S)) :=
    ((show Continuous (fun c : ℂ => c • S) by fun_prop).continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ c : ℂ in 𝓝[≠] 0, c • S ∈ rectangularClosure G 0 1 := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact rectangular_smul hs c hc
  change (0 : Matrix (Bits 1) (Bits 0) ℂ) ∈ closure (rectangularActual G 0 1)
  simpa only [zero_smul] using isClosed_closure.mem_of_tendsto ht he

theorem framedPreparations_zero (G : Library) (C : UnaryMatrixˣ) :
    (0 : Fin 2 → ℂ) ∈ framedPreparations G C := by
  rw [framedPreparations_iff]
  rw [Matrix.mulVec_zero]
  exact rectangular_state_zero G

theorem framedPreparations_scale (G : Library) (C : UnaryMatrixˣ)
    (v : Fin 2 → ℂ) (hv : v ∈ framedPreparations G C) (c : ℂ) (hc : c ≠ 0) :
    c • v ∈ framedPreparations G C := by
  rw [framedPreparations_iff] at hv ⊢
  have he : unaryVectorState ((C : UnaryMatrix).mulVec (c • v)) =
      c • unaryVectorState ((C : UnaryMatrix).mulVec v) := by
    rw [Matrix.mulVec_smul]
    rfl
  rw [he]
  exact rectangular_smul hv c hc

theorem framedPreparations_anchor (G : Library) (C : UnaryMatrixˣ) :
    ∃ v ∈ framedPreparations G C, v ≠ 0 := by
  let v := (↑(C⁻¹) : UnaryMatrix).mulVec ![1,0]
  have he : (C : UnaryMatrix).mulVec v = ![1,0] := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  refine ⟨v, ?_, ?_⟩
  · rw [framedPreparations_iff, he]
    exact unaryVectorState_basis_mem G
  · intro hz
    have h := congrFun he 0
    simp [hz] at h

theorem framedPreparations_action (G : Library) (C : UnaryMatrixˣ)
    (g : SpecialLinearGroup (Fin 2) ℝ)
    (hg : C * realSLtoComplexGL g * C⁻¹ ∈ physicalUnaryGroup G)
    (v : Fin 2 → ℂ) (hv : v ∈ framedPreparations G C) :
    ((g : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).mulVec v ∈ framedPreparations G C := by
  rw [framedPreparations_iff] at hv ⊢
  have ha := rectangular_mul hg.1 hv
  change unaryToPhysical (↑(C * realSLtoComplexGL g * C⁻¹) : UnaryMatrix) *
    unaryVectorState ((C : UnaryMatrix).mulVec v) ∈ rectangularClosure G 0 1 at ha
  rw [unaryVectorState_mul] at ha
  have he : (↑(C * realSLtoComplexGL g * C⁻¹) : UnaryMatrix).mulVec
      ((C : UnaryMatrix).mulVec v) =
      (C : UnaryMatrix).mulVec (((g : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).mulVec v) := by
    simp only [Units.val_mul, Matrix.mulVec_mulVec, mul_assoc, Units.inv_mul, mul_one,
      realSLtoComplexGL_coe]
  rwa [he] at ha

/-- Exact real-SL action field for the conjugated group used by the framed
pencil chart. Membership is transported back to the original physical group. -/
theorem framedPreparations_realSL_action (G : Library) (C : UnaryMatrixˣ)
    (hSL : (realSLtoComplexGL (ι := Fin 2)).range ≤
      (physicalUnaryGroup G).map (MulAut.conj C⁻¹).toMonoidHom) :
    ∀ g : SpecialLinearGroup (Fin 2) ℝ, ∀ v ∈ framedPreparations G C,
      ((g : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).mulVec v ∈ framedPreparations G C := by
  intro g v hv
  apply framedPreparations_action G C g _ v hv
  obtain ⟨u,hu,he⟩ := hSL ⟨g,rfl⟩
  have hh : C * realSLtoComplexGL g * C⁻¹ = u := by
    rw [← he]
    simp [MulAut.conj_apply, mul_assoc]
  rwa [hh]

end AmplitudeNorm.CoherentRealFrameRecovery
