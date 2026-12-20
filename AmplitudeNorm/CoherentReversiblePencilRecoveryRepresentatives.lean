import AmplitudeNorm.CoherentReversiblePencilRecoveryAllRays

/-! Canonical finite exceptions describe rays, not a restriction on which
nonzero representative of a physically preparable ray may be compiled. -/
noncomputable section
namespace AmplitudeNorm.CoherentReversiblePencilRecovery
open CoherentMeasurementRecovery CoherentControl ProjectiveGrid

 theorem pairState_scale (c : ℂ) (s : ℂ × ℂ) :
    pairState (c*s.1,c*s.2) = c • pairState s := by
  ext y x
  cases h : y 0 <;> simp [pairState, h]

 theorem normalize_preparation {G : Library} (s : ℂ × ℂ) (hs : NonzeroRay s)
    (hprep : pairState s ∈ rectangularClosure G 0 1) :
    ∃ c : ℂ, c ≠ 0 ∧ (c*s.1,c*s.2) ∈ allPreparationRays G := by
  by_cases h : s.1=0
  · have hb : s.2 ≠ 0 := hs.resolve_left (not_not.mpr h)
    refine ⟨s.2⁻¹,inv_ne_zero hb,?_,?_⟩
    · exact Or.inl (by simp [h,hb])
    · rw [pairState_scale]
      exact rectangular_smul hprep _ (inv_ne_zero hb)
  · refine ⟨s.1⁻¹,inv_ne_zero h,?_,?_⟩
    · exact Or.inr (by simp [h])
    · rw [pairState_scale]
      exact rectangular_smul hprep _ (inv_ne_zero h)

 theorem reversible_of_scaled {G : Library} (T : QMatrix 1) (c : ℂ) (hc : c ≠ 0)
    (hd : (c • T).det ≠ 0)
    (ht : c • T ∈ PhysicalFlowClosure.physicalClosure G 1)
    (hi : (c • T)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1) :
    T.det ≠ 0 ∧ T ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
      T⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  have hdT : T.det ≠ 0 := by
    intro he
    exact hd (by simp [Matrix.det_smul, he])
  have htT : T ∈ PhysicalFlowClosure.physicalClosure G 1 := by
    simpa [smul_smul,hc] using physicalClosure_smul ht c⁻¹ (inv_ne_zero hc)
  have hinv : T⁻¹ = c • (c • T)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    calc
      (c • (c • T)⁻¹) * T = (c • T)⁻¹ * (c • T) := by
        rw [Matrix.smul_mul,Matrix.mul_smul]
      _ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)
  exact ⟨hdT,htT,hinv ▸ physicalClosure_smul hi c hc⟩

 theorem compile_arbitrary_representative {G : Library} (A₀ A₁ : QMatrix 1)
    (B : Set (ℂ × ℂ))
    (hgood : ∀ s ∈ allPreparationRays G \ B,
      (s.1 • A₀+s.2 • A₁).det ≠ 0 ∧
      s.1 • A₀+s.2 • A₁ ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
      (s.1 • A₀+s.2 • A₁)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1)
    (t : ℂ × ℂ) (ht : NonzeroRay t)
    (hprep : pairState t ∈ rectangularClosure G 0 1)
    (havoid : ∀ w ∈ B, t.1*w.2 ≠ w.1*t.2) :
    (t.1 • A₀+t.2 • A₁).det ≠ 0 ∧
      t.1 • A₀+t.2 • A₁ ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
      (t.1 • A₀+t.2 • A₁)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  obtain ⟨c,hc,hs⟩ := normalize_preparation t ht hprep
  have hb : (c*t.1,c*t.2) ∉ B := by
    intro h
    exact havoid _ h (by ring)
  have h := hgood _ ⟨hs,hb⟩
  have he : (c*t.1) • A₀+(c*t.2) • A₁ = c • (t.1 • A₀+t.2 • A₁) := by
    simp [smul_add,smul_smul]
  change ((c*t.1) • A₀+(c*t.2) • A₁).det ≠ 0 ∧ _ at h
  rw [he] at h
  exact reversible_of_scaled _ c hc h.1 h.2.1 h.2.2

end AmplitudeNorm.CoherentReversiblePencilRecovery
