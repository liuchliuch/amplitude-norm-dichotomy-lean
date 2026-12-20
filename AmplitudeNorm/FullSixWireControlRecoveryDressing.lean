import AmplitudeNorm.FullSixWireControlRecoveryRealFrame

/-! Inverse-cap dressing in the real branch. All inverses below are algebraic
resource coordinates, never additional physical gates. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.FullSixWireControlRecovery
open FullSixWireControlResume FullSixWireControl

/-- The ordinary adjugate dressing of a two-index tensor. -/
def tensorDressing (C : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  fun a b => (if a then (if b then -C false true else C false false)
    else (if b then C true true else -C true false)) /
      (C false false * C true true - C false true * C true false)

theorem tensorDressing_real (C : Matrix Bool Bool ℂ)
    (hC : ∀ a b, (C a b).im = 0) : ∀ a b, (tensorDressing C a b).im = 0 := by
  intro a b
  have hd : (C false false * C true true - C false true * C true false).im = 0 := by
    simp [Complex.sub_im, real_mul (hC false false) (hC true true),
      real_mul (hC false true) (hC true false)]
  cases a <;> cases b <;> simp [tensorDressing, Complex.div_im, hC, hd]

/-- Transport through a common diagonal frame commutes with inverse-cap
resource dressing, up to one scalar shared by all four entries. -/
theorem tensorDressing_transport (D : DiagonalUnaryFrame) (ν : ℂ) (hν : ν ≠ 0)
    (C : Matrix Bool Bool ℂ) : ∀ a b,
    tensorDressing (fun a b => ν * (D.entry a * D.entry b * C a b)) a b =
      (ν * (D.entry false * D.entry true))⁻¹ * (D.entry a)⁻¹ *
        tensorDressing C a b * D.entry b := by
  intro a b
  have h0 := entry_ne_zero D false
  have h1 := entry_ne_zero D true
  by_cases hd : C false false * C true true - C false true * C true false = 0
  · have hz : (ν * (D.entry false * D.entry false * C false false)) *
        (ν * (D.entry true * D.entry true * C true true)) -
        (ν * (D.entry false * D.entry true * C false true)) *
        (ν * (D.entry true * D.entry false * C true false)) = 0 := by
      calc
        _ = ν^2 * (D.entry false)^2 * (D.entry true)^2 *
            (C false false * C true true - C false true * C true false) := by ring
        _ = 0 := by rw [hd]; ring
    cases a <;> cases b <;> simp [tensorDressing, hd, hz]
  · have he : (ν * (D.entry false * D.entry false * C false false)) *
        (ν * (D.entry true * D.entry true * C true true)) -
        (ν * (D.entry false * D.entry true * C false true)) *
        (ν * (D.entry true * D.entry false * C true false)) =
        ν^2 * (D.entry false)^2 * (D.entry true)^2 *
          (C false false * C true true - C false true * C true false) := by ring
    cases a <;> cases b <;> simp only [tensorDressing, Bool.false_eq_true,
      Bool.true_eq_false, ite_true, ite_false, he]
    all_goals field_simp
    all_goals ring

/-- Every entry of the inverse-cap resource dressing has the same projective
real phase after transport. No sparsity of the actual cap is needed. -/
theorem capDressing_projectively_real (D : DiagonalUnaryFrame) {G : Library}
    (hG : NativeProjectivelyReal D G) (β : Gadget G 2 0) :
    ∃ η : ℂ, η ≠ 0 ∧ ∀ a b,
      (η * (D.entry a)⁻¹ * capDressing β a b * D.entry b).im = 0 := by
  obtain ⟨ν,hν,hr⟩ := cap_projectively_real D hG β
  refine ⟨(ν * (D.entry false * D.entry true))⁻¹,
    inv_ne_zero (mul_ne_zero hν (mul_ne_zero (entry_ne_zero D false) (entry_ne_zero D true))),?_⟩
  intro a b
  have he : capDressing β = tensorDressing (capCoefficient β) := by
    funext a b
    simp only [capDressing, tensorDressing, cap_det]
  rw [he, ← tensorDressing_transport D ν hν (capCoefficient β) a b]
  exact tensorDressing_real _ hr a b

open DualRailResource
open scoped BigOperators

/-- The scalar is independent of the resource word and input assignment. -/
def dressingScalar (s : Shape) (η : ℂ) : ℂ :=
  ∏ i : Fin 6, if inputResourceWire s i then η else 1

theorem dressingScalar_ne_zero (s : Shape) {η : ℂ} (hη : η ≠ 0) :
    dressingScalar s η ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  split_ifs <;> simp_all

/-- All six physical coordinates transform together, with one scalar. -/
theorem dressing_transport (D : DiagonalUnaryFrame) (s : Shape)
    (η : ℂ) (R : Matrix Bool Bool ℂ) (w u : Bits 6) :
    dressing s (fun a b => η * (D.entry a)⁻¹ * R a b * D.entry b) w u =
      dressingScalar s η * (D.tensorEntry w)⁻¹ * dressing s R w u * D.tensorEntry u := by
  have he (i : Fin 6) :
      (if inputResourceWire s i then (show Matrix Bool Bool ℂ from fun a b => η * (D.entry a)⁻¹ * R a b * D.entry b) else 1) (w i) (u i) =
        (if inputResourceWire s i then η else 1) * (D.entry (w i))⁻¹ *
          (if inputResourceWire s i then R else 1) (w i) (u i) * D.entry (u i) := by
    split_ifs
    · rfl
    · simp only [Matrix.one_apply]
      split_ifs with h
      · rw [h]
        simp [entry_ne_zero D]
      · simp
  simp only [dressing, ConditionalHopping.productMatrix, he,
    Finset.prod_mul_distrib, dressingScalar, DiagonalUnaryFrame.tensorEntry,
    Finset.prod_inv_distrib]

theorem dressing_real (s : Shape) (R : Matrix Bool Bool ℂ)
    (hR : ∀ a b, (R a b).im = 0) : ∀ w u, (dressing s R w u).im = 0 := by
  intro w u
  apply real_prod
  intro i hi
  dsimp only
  split_ifs
  · exact hR _ _
  · simp only [Matrix.one_apply]
    split_ifs <;> simp

theorem raw_real (s : Shape) (M : Operator s) (hM : ∀ y x, (M y x).im = 0) :
    ∀ w, (raw s M w).im = 0 := by
  intro w
  apply real_sum
  intro z
  split_ifs
  · exact hM _ _
  · simp

/-- The normalized-cap resource coordinates are genuinely real, not merely
complex approximants to a real closure point. -/
theorem dressed_coordinates_real (s : Shape) (M : Operator s)
    (hM : ∀ y x, (M y x).im = 0) (C : Matrix Bool Bool ℂ)
    (hC : ∀ a b, (C a b).im = 0) :
    ∀ w, ((dressing s (tensorDressing C)).mulVec (raw s M) w).im = 0 := by
  intro w
  apply real_sum
  intro u
  exact real_mul (dressing_real s _ (tensorDressing_real C hC) w u) (raw_real s M hM u)

/-- A single phase transports the complete dressed resource, not merely its
code-space restriction. The weight-three bare resource cancels the common frame. -/
theorem dressed_raw_transport (D : DiagonalUnaryFrame) (s : Shape) (M : Operator s)
    (η : ℂ) (R : Matrix Bool Bool ℂ) (w : Bits 6) :
    frameValue D w *
      (dressing s (fun a b => η * (D.entry a)⁻¹ * R a b * D.entry b)).mulVec (raw s M) w =
      dressingScalar s η * (dressing s R).mulVec (raw s M) w := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [dressing_transport]
  by_cases hz : raw s M u = 0
  · simp [hz]
  · rw [tensorEntry_weight_three D u (raw_support s M u hz)]
    unfold frameValue
    have hw := D.tensorEntry_ne_zero w
    have h0 := entry_ne_zero D false
    have h1 := entry_ne_zero D true
    field_simp

end AmplitudeNorm.FullSixWireControlRecovery
