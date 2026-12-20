import AmplitudeNorm.FullSixWireControlRecoveryDressing

/-! Real six-rail resource certificates from actual full-rank caps, without
an odd-cap hypothesis. The frame is a coordinate change, not a physical gate. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.FullSixWireControlRecovery
open FullSixWireControlResume FullSixWireControl DualRailResource
open PhysicalExtraction CompilerResourceExtraction
open scoped BigOperators

def realDressedRaw (D : DiagonalUnaryFrame) (s : Shape) (M : Operator s)
    {G : Library} (β : Gadget G 2 0) (η : ℂ) : Bits 6 → ℂ :=
  (dressing s (fun a b => η * (D.entry a)⁻¹ * capDressing β a b * D.entry b)).mulVec (raw s M)

theorem realDressedRaw_transport (D : DiagonalUnaryFrame) (s : Shape) (M : Operator s)
    {G : Library} (β : Gadget G 2 0) (η : ℂ) (w : Bits 6) :
    frameValue D w * realDressedRaw D s M β η w = dressingScalar s η * dressedRaw s M β w :=
  dressed_raw_transport D s M η (capDressing β) w

theorem realDressedRaw_real (D : DiagonalUnaryFrame) (s : Shape) (M : Operator s)
    (hM : ∀ y x, (M y x).im = 0) {G : Library} (β : Gadget G 2 0) (η : ℂ)
    (hR : ∀ a b, (η * (D.entry a)⁻¹ * capDressing β a b * D.entry b).im = 0) :
    ∀ w, (realDressedRaw D s M β η w).im = 0 := by
  intro w
  apply real_sum
  intro u
  exact real_mul (dressing_real s _ hR w u) (raw_real s M hM u)

theorem realDressedRaw_algebraic (D : DiagonalUnaryFrame)
    (hD : ∀ b, IsAlgebraic ℚ (D.entry b)) (s : Shape) (M : Operator s)
    (hM : ∀ y x, IsAlgebraic ℚ (M y x)) {G : Library} (β : Gadget G 2 0) (η : ℂ)
    (hη : IsAlgebraic ℚ η) : ∀ w, IsAlgebraic ℚ (realDressedRaw D s M β η w) := by
  intro w
  unfold realDressedRaw Matrix.mulVec dotProduct
  apply CliffordAlgebraic.algebraic_sum
  intro u hu
  apply IsAlgebraic.mul _ (raw_algebraic s M hM u)
  unfold dressing ConditionalHopping.productMatrix
  apply CliffordAlgebraic.algebraic_prod
  intro i hi
  dsimp only
  split_ifs
  · exact ((hη.mul (hD _).inv).mul (capDressing_algebraic β _ _)).mul (hD _)
  · simp only [Matrix.one_apply]
    split_ifs <;> first | exact isAlgebraic_one | exact isAlgebraic_zero

theorem realDressedRaw_ne_zero (D : DiagonalUnaryFrame) (s : Shape) (M : Operator s)
    (hM : M ≠ 0) {G : Library} (β : Gadget G 2 0) (hβ : (capMatrix β).det ≠ 0)
    (η : ℂ) (hη : η ≠ 0) : realDressedRaw D s M β η ≠ 0 := by
  intro hz
  apply dressedRaw_ne_zero s M hM β hβ
  funext w
  have h := realDressedRaw_transport D s M β η w
  rw [hz] at h
  have hz' : dressingScalar s η * dressedRaw s M β w = 0 := by simpa using h.symm
  exact (mul_eq_zero.mp hz').resolve_left (dressingScalar_ne_zero s hη)

/-- One fixed, algebraic, genuinely real unit vector realizes the entire
encoded operator through the actual cap and the same common diagonal frame. -/
theorem exists_real_resource (D : DiagonalUnaryFrame)
    (hD : ∀ b, IsAlgebraic ℚ (D.entry b)) {G : Library}
    (hG : NativeProjectivelyReal D G) (s : Shape) (M : Operator s)
    (hM : M ≠ 0) (hMa : ∀ y x, IsAlgebraic ℚ (M y x))
    (hMr : ∀ y x, (M y x).im = 0)
    (β : Gadget G 2 0) (hβ : (capMatrix β).det ≠ 0) :
    ∃ ψ : Bits 6 → ℂ, ∃ κ : ℂ, κ ≠ 0 ∧ IsAlgebraic ℚ κ ∧
      (∀ w, IsAlgebraic ℚ (ψ w)) ∧ (∀ w, (ψ w).im = 0) ∧
      ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Bits 6))‖ = 1 ∧
      gadgetOperator (extractor s β)
        (WithLp.toLp 2 (fun w => frameValue D w * ψ w)) = κ • encodedOperator s M := by
  obtain ⟨ν,hν,hνa,hr⟩ := cap_algebraic_real_normalization D hD hG β hβ
  let η := (ν * (D.entry false * D.entry true))⁻¹
  have hη : η ≠ 0 := inv_ne_zero (mul_ne_zero hν (mul_ne_zero (entry_ne_zero D false) (entry_ne_zero D true)))
  have hηa : IsAlgebraic ℚ η := (hνa.mul ((hD false).mul (hD true))).inv
  have hR : ∀ a b, (η * (D.entry a)⁻¹ * capDressing β a b * D.entry b).im = 0 := by
    intro a b
    have he : capDressing β = tensorDressing (capCoefficient β) := by
      funext a b
      simp only [capDressing, tensorDressing, cap_det]
    dsimp only [η]
    rw [he, ← tensorDressing_transport D ν hν (capCoefficient β) a b]
    exact tensorDressing_real _ hr a b
  let r := realDressedRaw D s M β η
  have hra : ∀ w, IsAlgebraic ℚ (r w) := realDressedRaw_algebraic D hD s M hMa β η hηa
  have hrr : ∀ w, (r w).im = 0 := realDressedRaw_real D s M hMr β η hR
  have hr0 : r ≠ 0 := realDressedRaw_ne_zero D s M hM β hβ η hη
  let q : ℂ := (‖(WithLp.toLp 2 r : EuclideanSpace ℂ (Bits 6))‖ : ℂ)⁻¹
  have hq : q ≠ 0 := by
    apply inv_ne_zero
    apply Complex.ofReal_ne_zero.mpr
    apply norm_ne_zero_iff.mpr
    intro hz
    exact hr0 (congrArg WithLp.ofLp hz)
  have hqa : IsAlgebraic ℚ q := (AlgebraicVectorNorm.euclidean_norm_algebraic r hra).inv
  have hka : IsAlgebraic ℚ (dressingScalar s η) :=
    CliffordAlgebraic.algebraic_prod _ _ (by intro i hi; split_ifs <;> first | exact hηa | exact isAlgebraic_one)
  refine ⟨AlgebraicVectorNorm.normalized r, q * dressingScalar s η,
    mul_ne_zero hq (dressingScalar_ne_zero s hη), hqa.mul hka,
    AlgebraicVectorNorm.normalized_algebraic r hra, ?_,
    AlgebraicVectorNorm.normalized_norm r hr0, ?_⟩
  · intro w
    simp [AlgebraicVectorNorm.normalized, Complex.div_im, hrr]
  · have he : (WithLp.toLp 2 (fun w => frameValue D w * AlgebraicVectorNorm.normalized r w) :
        EuclideanSpace ℂ (Bits 6)) = (q * dressingScalar s η) • WithLp.toLp 2 (dressedRaw s M β) := by
      ext w
      change frameValue D w * (r w / _) = (q * dressingScalar s η) * dressedRaw s M β w
      have ht := realDressedRaw_transport D s M β η w
      change frameValue D w * r w = _ at ht
      simp only [div_eq_mul_inv]
      change frameValue D w * (r w * q) = _
      rw [← mul_assoc, ht]
      ring
    rw [he, gadgetOperator_smul]
    congr 1
    unfold gadgetOperator encodedOperator
    rw [dressedRaw_extraction s M β hβ]

end AmplitudeNorm.FullSixWireControlRecovery
