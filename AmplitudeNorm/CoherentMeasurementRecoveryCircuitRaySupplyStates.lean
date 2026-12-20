import AmplitudeNorm.CoherentMeasurementRecoveryCircuitRaySupplyGeometry
import AmplitudeNorm.CoherentControlThreeRays

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open CoherentControl ProjectiveGrid CompactUnary

/-- Normalize a preparable state only by an external nonzero scalar; effects
use CONJUGATED state coordinates, exactly as required by the adjoint compiler. -/
theorem canonical_effect_normalization (w : UnaryState) (hw : w ≠ 0) :
    ∃ v : ℂ × ℂ, CanonicalPair v ∧ ∃ c : ℂ, c ≠ 0 ∧ (pairEffect v).conjTranspose = c • w := by
  classical
  let a := w (fun _ => false) Fin.elim0
  let b := w (fun _ => true) Fin.elim0
  have ha0 : w (fun _ => false) Fin.elim0 = a := rfl
  have hb0 : w (fun _ => true) Fin.elim0 = b := rfl
  have hn : a ≠ 0 ∨ b ≠ 0 := nonzero_coordinates w hw
  by_cases ha : a=0
  · have hb : b ≠ 0 := hn.resolve_left (not_not.mpr ha)
    refine ⟨(0,1), Or.inl rfl, b⁻¹, inv_ne_zero hb, ?_⟩
    funext y z
    have hy : y = fun _ => y 0 := funext (fun i => congrArg y (Subsingleton.elim i 0))
    have hz : z = Fin.elim0 := Subsingleton.elim _ _
    rw [hy, hz]
    cases h : y 0 <;> simp [pairEffect, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, ha0, hb0, ha, hb, h]
  · refine ⟨(1, star (b/a)), Or.inr rfl, a⁻¹, inv_ne_zero ha, ?_⟩
    funext y z
    have hy : y = fun _ => y 0 := funext (fun i => congrArg y (Subsingleton.elim i 0))
    have hz : z = Fin.elim0 := Subsingleton.elim _ _
    rw [hy, hz]
    cases h : y 0 <;> simp [pairEffect, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, ha0, hb0, ha, h, div_eq_mul_inv, mul_comm]

theorem orthogonalClosureState_smul {G : Library} (w : UnaryState)
    (hw : OrthogonalClosureState G w) (c : ℂ) (hc : c ≠ 0) :
    OrthogonalClosureState G (c • w) := by
  obtain ⟨hwa, hwn, u, hua, hun, ho⟩ := hw
  refine ⟨rectangular_smul hwa c hc, smul_ne_zero hc hwn, u, hua, hun, ?_⟩
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, ho, smul_zero]

theorem orthogonalClosureState_companion {G : Library} {v w : UnaryState}
    (hv : OrthogonalClosureState G v)
    (hwa : w ∈ rectangularClosure G 0 1) (hwn : w ≠ 0) (ho : v.conjTranspose * w = 0) :
    OrthogonalClosureState G w := by
  refine ⟨hwa, hwn, v, hv.1, hv.2.1, ?_⟩
  have h := congrArg Matrix.conjTranspose ho
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] using h

/-- The canonical effect representatives whose adjoints are genuinely
orthogonally preparable. -/
def canonicalEffectRays (G : Library) : Set (ℂ × ℂ) :=
  {v | CanonicalPair v ∧ OrthogonalClosureState G (pairEffect v).conjTranspose}

theorem canonicalEffectRays_available {G : Library} {v : ℂ × ℂ}
    (hv : v ∈ canonicalEffectRays G) : pairEffect v ∈ rectangularClosure G 1 0 := by
  simpa only [Matrix.conjTranspose_conjTranspose] using rectangular_adjoint hv.2.1

theorem canonicalEffectRays_partner {G : Library} {v : ℂ × ℂ}
    (hv : v ∈ canonicalEffectRays G) : rayPartner v ∈ canonicalEffectRays G := by
  obtain ⟨w, hwa, hwn, ho⟩ := hv.2.2.2
  obtain ⟨u, hu, c, hc, he⟩ := canonical_effect_normalization w hwn
  have hwu := orthogonalClosureState_smul w
    (orthogonalClosureState_companion hv.2 hwa hwn ho) c hc
  rw [← he] at hwu
  have ho' : v.1 * star u.1 + v.2 * star u.2 = 0 := by
    have hm : pairEffect v * (pairEffect u).conjTranspose = 0 := by
      rw [he, Matrix.mul_smul]
      simpa only [Matrix.conjTranspose_conjTranspose, smul_zero] using congrArg (fun M => c • M) ho
    have h := congrArg (fun M : Matrix (Bits 0) (Bits 0) ℂ => M Fin.elim0 Fin.elim0) hm
    simpa only [Matrix.mul_apply, unary_sum, Matrix.conjTranspose_apply, pairEffect,
      Bool.false_eq_true, ite_false, ite_true, Matrix.zero_apply] using h
  have hu_eq := canonical_orthogonal_unique hv.1 hu ho'
  rw [← hu_eq]
  exact ⟨hu, hwu⟩

/-- Nonzero scalar normalization preserves the projective chart. -/
theorem chart_smul_pair (v : ℂ × ℂ) (c : ℂ) (hc : c ≠ 0) :
    chart (c*v.1, c*v.2) = chart v := by
  classical
  by_cases h : v.1=0
  · simp [chart, h]
  · simp only [chart, h, hc, mul_ne_zero hc h, ite_false, Option.some.injEq]
    field_simp

/-- Every original orthogonal-state chart occurs among the canonical effect
adjoints. This proves infinitude without assuming arbitrary conjugated rays
are preparable as states. -/
theorem orthogonalRaySet_covered (G : Library) :
    orthogonalRaySet G ⊆ (fun v => chart (coordinates (pairEffect v).conjTranspose)) '' canonicalEffectRays G := by
  rintro q ⟨w, hw, rfl⟩
  obtain ⟨v, hv, c, hc, he⟩ := canonical_effect_normalization w hw.2.1
  refine ⟨v, ⟨hv, ?_⟩, ?_⟩
  · rw [he]
    exact orthogonalClosureState_smul w hw c hc
  · change chart (coordinates (pairEffect v).conjTranspose) = chart (coordinates w)
    rw [he]
    change chart (c*(coordinates w).1, c*(coordinates w).2) = chart (coordinates w)
    exact chart_smul_pair _ c hc

theorem canonicalEffectRays_infinite {G : Library} (hQ : (orthogonalRaySet G).Infinite) :
    (canonicalEffectRays G).Infinite := by
  intro hf
  exact hQ ((hf.image _).subset (orthogonalRaySet_covered G))

/-- A fully physical RaySupply from the original infinite orthogonal ray set.
The partner is an involution on all pairs, with identity off canonical pairs. -/
def raySupplyOfInfinite {G : Library} (hQ : (orthogonalRaySet G).Infinite) : RaySupply G where
  rays := canonicalEffectRays G
  infinite := canonicalEffectRays_infinite hQ
  nonzero := fun _ hv => canonicalPair_nonzero hv.1
  distinct := fun _ hv _ hu hne => canonicalPair_distinct hv.1 hu.1 hne
  partner := rayPartner
  injective := rayPartner_involutive.injective
  closed := fun _ hv => canonicalEffectRays_partner hv
  effect := pairEffect
  available := fun _ hv => canonicalEffectRays_available hv
  effect_ne_zero := fun _ hv => pairEffect_ne_zero (canonicalPair_nonzero hv.1)
  orthogonal := fun _ hv => rayPartner_orthogonal hv.1

theorem raySupplyOfInfinite_coordinates {G : Library} (hQ : (orthogonalRaySet G).Infinite)
    (v : ℂ × ℂ) (b : Bool) :
    (raySupplyOfInfinite hQ).effect v Fin.elim0 (fun _ => b) = if b then v.2 else v.1 := rfl

end AmplitudeNorm.CoherentMeasurementRecovery
