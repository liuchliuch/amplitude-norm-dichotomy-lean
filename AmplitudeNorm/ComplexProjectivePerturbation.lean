import AmplitudeNorm.PerturbedAtlas
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Quantitative neighborhoods of affine projective maps

Real or complex block operators are used here. The scalar denominator and vector numerator
are the blocks of the actual linear map on `K × E`, not independently assumed
projective approximations. The estimates supply the perturbation hypotheses of
`PerturbedAtlas`; selection of physical maps from density is separate.
-/
namespace AmplitudeNorm.ComplexProjectivePerturbation
variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]

noncomputable def denominator (α : K) (β : E →L[K] K) (z : E) := α + β z
noncomputable def action (α : K) (β : E →L[K] K) (c : E) (D : E →L[K] E)
    (z : E) : E := (denominator α β z)⁻¹ • (c + D z)
noncomputable def reference (a z : E) := a + (1 / 4 : K) • z
noncomputable def error (a : E) (α : K) (β : E →L[K] K) (c : E)
    (D : E →L[K] E) (z : E) := action α β c D z - reference (K := K) a z
noncomputable def residual (a : E) (α : K) (β : E →L[K] K) (c : E)
    (D : E →L[K] E) (z : E) :=
  (c - a) + (D - (1 / 4 : K) • ContinuousLinearMap.id K E) z -
    (denominator α β z - 1) • reference (K := K) a z

theorem error_eq (a : E) (α : K) (β : E →L[K] K) (c : E)
    (D : E →L[K] E) (z : E) (hd : denominator α β z ≠ 0) :
    error a α β c D z = (denominator α β z)⁻¹ • residual a α β c D z := by
  have h : residual a α β c D z = c + D z - denominator α β z • reference (K := K) a z := by
    simp [residual, reference, sub_smul, smul_add]
    module
  rw [error, action, h, smul_sub, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem denominator_close {α : K} {δ R : ℝ} {β : E →L[K] K}
    (hα : ‖α - 1‖ ≤ δ) (hβ : ‖β‖ ≤ δ) {z : E} (hz : ‖z‖ ≤ 3 * R)
    (hδ : 0 ≤ δ) : ‖denominator α β z - 1‖ ≤ δ * (1 + 3 * R) := by
  have hb := β.le_opNorm z
  have hβz : ‖β z‖ ≤ δ * (3 * R) := by
    calc
      ‖β z‖ ≤ ‖β‖ * ‖z‖ := hb
      _ ≤ δ * ‖z‖ := mul_le_mul_of_nonneg_right hβ (norm_nonneg _)
      _ ≤ δ * (3 * R) := mul_le_mul_of_nonneg_left hz hδ
  have he : denominator α β z - 1 = (α - 1) + β z := by unfold denominator; ring
  rw [he]
  calc
    ‖α - 1 + β z‖ ≤ ‖α - 1‖ + ‖β z‖ := norm_add_le _ _
    _ ≤ δ * (1 + 3 * R) := by nlinarith

theorem inverse_bounds {d : K} (hd : ‖d - 1‖ ≤ 1 / 2) :
    d ≠ 0 ∧ ‖d⁻¹‖ ≤ 2 := by
  have h := norm_sub_norm_le (1 : K) d
  rw [norm_one, norm_sub_rev] at h
  have hp : 0 < ‖d‖ := by linarith
  refine ⟨norm_pos_iff.mp hp, ?_⟩
  rw [norm_inv]
  have hi : ‖d‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := (inv_le_inv₀ hp (by norm_num)).2 (by linarith)
  norm_num at hi ⊢
  exact hi

theorem reference_bound {a z : E} {R : ℝ} (ha : ‖a‖ ≤ R)
    (hz : ‖z‖ ≤ 3 * R) : ‖reference (K := K) a z‖ ≤ 2 * R := by
  have h := norm_add_le a ((1 / 4 : K) • z)
  norm_num [norm_smul, norm_div, RCLike.norm_ofNat] at h
  dsimp [reference]
  linarith [norm_nonneg a]

theorem residual_bound {a c : E} {α : K} {δ R : ℝ} {β : E →L[K] K}
    {D : E →L[K] E} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (ha : ‖a‖ ≤ R)
    (hα : ‖α - 1‖ ≤ δ) (hβ : ‖β‖ ≤ δ) (hc : ‖c - a‖ ≤ δ)
    (hD : ‖D - (1 / 4 : K) • ContinuousLinearMap.id K E‖ ≤ δ)
    {z : E} (hz : ‖z‖ ≤ 3 * R) :
    ‖residual a α β c D z‖ ≤ δ * ((1 + 3 * R) * (1 + 2 * R)) := by
  have hDz : ‖(D - (1 / 4 : K) • ContinuousLinearMap.id K E) z‖ ≤ δ * (3 * R) := by
    calc
      _ ≤ ‖D - (1 / 4 : K) • ContinuousLinearMap.id K E‖ * ‖z‖ :=
        (D - (1 / 4 : K) • ContinuousLinearMap.id K E).le_opNorm z
      _ ≤ δ * ‖z‖ := mul_le_mul_of_nonneg_right hD (norm_nonneg _)
      _ ≤ δ * (3 * R) := mul_le_mul_of_nonneg_left hz hδ
  have hs : ‖(denominator α β z - 1) • reference (K := K) a z‖ ≤
      (δ * (1 + 3 * R)) * (2 * R) := by
    rw [norm_smul]
    exact mul_le_mul (denominator_close hα hβ hz hδ) (reference_bound (K := K) ha hz)
      (norm_nonneg _) (by positivity)
  have h₁ := norm_add_le (c - a) ((D - (1 / 4 : K) • ContinuousLinearMap.id K E) z)
  have h₂ := norm_sub_le ((c - a) + (D - (1 / 4 : K) • ContinuousLinearMap.id K E) z)
    ((denominator α β z - 1) • reference (K := K) a z)
  dsimp [residual]
  nlinarith

theorem denominator_sub (α : K) (β : E →L[K] K) (x y : E) :
    denominator α β x - denominator α β y = β (x - y) := by
  simp [denominator, map_sub]

theorem residual_lipschitz {a c : E} {α : K} {δ R : ℝ} {β : E →L[K] K}
    {D : E →L[K] E} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (ha : ‖a‖ ≤ R)
    (hα : ‖α - 1‖ ≤ δ) (hβ : ‖β‖ ≤ δ)
    (hD : ‖D - (1 / 4 : K) • ContinuousLinearMap.id K E‖ ≤ δ)
    {x y : E} (hx : ‖x‖ ≤ 3 * R) (hy : ‖y‖ ≤ 3 * R) :
    ‖residual a α β c D x - residual a α β c D y‖ ≤
      (2 * δ * ((1 + 3 * R) * (1 + 2 * R))) * ‖x - y‖ := by
  let L := D - (1 / 4 : K) • ContinuousLinearMap.id K E
  have hL : ‖L (x - y)‖ ≤ δ * ‖x - y‖ := by
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have hb : ‖β (x - y)‖ ≤ δ * ‖x - y‖ :=
    (β.le_opNorm _).trans (mul_le_mul_of_nonneg_right hβ (norm_nonneg _))
  have heq : residual a α β c D x - residual a α β c D y =
      L (x - y) - (denominator α β x - 1) • ((1 / 4 : K) • (x - y)) -
        β (x - y) • reference (K := K) a y := by
    simp [residual, L, reference, denominator, map_sub, smul_sub, sub_smul, smul_add]
    module
  have h₁ : ‖(denominator α β x - 1) • ((1 / 4 : K) • (x - y))‖ ≤
      (δ * (1 + 3 * R)) * ((1 / 4 : ℝ) * ‖x - y‖) := by
    rw [norm_smul, norm_smul]
    norm_num [norm_div, RCLike.norm_ofNat]
    exact mul_le_mul_of_nonneg_right (denominator_close hα hβ hx hδ) (by positivity)
  have h₂ : ‖β (x - y) • reference (K := K) a y‖ ≤ (δ * ‖x - y‖) * (2 * R) := by
    rw [norm_smul]
    exact mul_le_mul hb (reference_bound (K := K) ha hy) (norm_nonneg _) (by positivity)
  rw [heq]
  have h₃ := norm_sub_le (L (x - y))
    ((denominator α β x - 1) • ((1 / 4 : K) • (x - y)))
  have h₄ := norm_sub_le
    (L (x - y) - (denominator α β x - 1) • ((1 / 4 : K) • (x - y)))
    (β (x - y) • reference (K := K) a y)
  have ht : 0 ≤ δ * ‖x - y‖ := by positivity
  have hRt : 0 ≤ R * (δ * ‖x - y‖) := by positivity
  have hRRt : 0 ≤ R ^ 2 * (δ * ‖x - y‖) := by positivity
  nlinarith

theorem inverse_sub_bound {α : K} {δ R : ℝ} {β : E →L[K] K}
    (hδ : 0 ≤ δ) (hα : ‖α - 1‖ ≤ δ) (hβ : ‖β‖ ≤ δ)
    (hsmall : δ * (1 + 3 * R) ≤ 1 / 2)
    {x y : E} (hx : ‖x‖ ≤ 3 * R) (hy : ‖y‖ ≤ 3 * R) :
    ‖(denominator α β x)⁻¹ - (denominator α β y)⁻¹‖ ≤ 4 * δ * ‖x - y‖ := by
  obtain ⟨hnx, hix⟩ := inverse_bounds ((denominator_close hα hβ hx hδ).trans hsmall)
  obtain ⟨hny, hiy⟩ := inverse_bounds ((denominator_close hα hβ hy hδ).trans hsmall)
  have heq : (denominator α β x)⁻¹ - (denominator α β y)⁻¹ =
      (denominator α β x)⁻¹ * (denominator α β y)⁻¹ *
        (denominator α β y - denominator α β x) := by
    field_simp
  rw [heq, norm_mul, norm_mul]
  have hb : ‖denominator α β y - denominator α β x‖ ≤ δ * ‖x - y‖ := by
    rw [denominator_sub]
    calc
      ‖β (y - x)‖ ≤ ‖β‖ * ‖y - x‖ := β.le_opNorm _
      _ ≤ δ * ‖y - x‖ := mul_le_mul_of_nonneg_right hβ (norm_nonneg _)
      _ = δ * ‖x - y‖ := by rw [norm_sub_rev]
  have hip : ‖(denominator α β x)⁻¹‖ * ‖(denominator α β y)⁻¹‖ ≤ 4 := by
    nlinarith [norm_nonneg ((denominator α β x)⁻¹), norm_nonneg ((denominator α β y)⁻¹)]
  calc
    _ ≤ 4 * (δ * ‖x - y‖) := mul_le_mul hip hb (norm_nonneg _) (by norm_num)
    _ = _ := by ring

/-- Explicit block-norm conditions imply the two perturbation estimates.
No regularity or size hypothesis on the projective error is assumed. -/
theorem quantitative_bounds {a c : E} {α : K} {δ R : ℝ} {β : E →L[K] K}
    {D : E →L[K] E} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδone : δ ≤ 1)
    (hsize : δ * ((1 + 3 * R) * (1 + 2 * R)) ≤ R / 32)
    (hlipsize : δ * ((1 + 3 * R) * (1 + 2 * R)) ≤ 1 / 96)
    (ha : ‖a‖ ≤ R) (hα : ‖α - 1‖ ≤ δ) (hβ : ‖β‖ ≤ δ)
    (hc : ‖c - a‖ ≤ δ)
    (hD : ‖D - (1 / 4 : K) • ContinuousLinearMap.id K E‖ ≤ δ) :
    (∀ z, ‖z‖ ≤ 3 * R → denominator α β z ≠ 0) ∧
    (∀ z, ‖z‖ ≤ 3 * R → ‖error a α β c D z‖ ≤ R / 16) ∧
    (∀ x, ‖x‖ ≤ 3 * R → ∀ y, ‖y‖ ≤ 3 * R →
      ‖error a α β c D x - error a α β c D y‖ ≤ (1 / 12 : ℝ) * ‖x - y‖) := by
  let T := (1 + 3 * R) * (1 + 2 * R)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hsmall : δ * (1 + 3 * R) ≤ 1 / 2 := by
    have hprod : 0 ≤ (δ * (1 + 3 * R)) * (2 * R) := by positivity
    nlinarith
  have hinv (z : E) (hz : ‖z‖ ≤ 3 * R) :=
    inverse_bounds ((denominator_close hα hβ hz hδ).trans hsmall)
  refine ⟨fun z hz => (hinv z hz).1, ?_, ?_⟩
  · intro z hz
    rw [error_eq _ _ _ _ _ _ (hinv z hz).1, norm_smul]
    have hb := mul_le_mul (hinv z hz).2 (residual_bound hR hδ ha hα hβ hc hD hz)
      (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  · intro x hx y hy
    rw [error_eq _ _ _ _ _ _ (hinv x hx).1, error_eq _ _ _ _ _ _ (hinv y hy).1]
    have heq : (denominator α β x)⁻¹ • residual a α β c D x -
        (denominator α β y)⁻¹ • residual a α β c D y =
        (denominator α β x)⁻¹ • (residual a α β c D x - residual a α β c D y) +
        ((denominator α β x)⁻¹ - (denominator α β y)⁻¹) • residual a α β c D y := by
      module
    rw [heq]
    have hfirst : ‖(denominator α β x)⁻¹ •
        (residual a α β c D x - residual a α β c D y)‖ ≤
        4 * δ * T * ‖x - y‖ := by
      rw [norm_smul]
      have hb := mul_le_mul (hinv x hx).2 (residual_lipschitz (c := c) hR hδ ha hα hβ hD hx hy)
        (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      dsimp [T] at *
      nlinarith
    have hsecond : ‖((denominator α β x)⁻¹ - (denominator α β y)⁻¹) •
        residual a α β c D y‖ ≤ (4 * δ * ‖x - y‖) * (δ * T) := by
      rw [norm_smul]
      exact mul_le_mul (inverse_sub_bound hδ hα hβ hsmall hx hy)
        (residual_bound hR hδ ha hα hβ hc hD hy) (norm_nonneg _) (by positivity)
    have hsimp : (4 * δ * ‖x - y‖) * (δ * T) ≤ 4 * δ * T * ‖x - y‖ := by
      have hb := mul_le_mul_of_nonneg_right hδone (show 0 ≤ 4 * δ * T * ‖x - y‖ by positivity)
      nlinarith
    have htotal := norm_add_le
      ((denominator α β x)⁻¹ • (residual a α β c D x - residual a α β c D y))
      (((denominator α β x)⁻¹ - (denominator α β y)⁻¹) • residual a α β c D y)
    have hfinal := mul_le_mul_of_nonneg_right hlipsize (norm_nonneg (x - y))
    change δ * T * ‖x - y‖ ≤ _ at hfinal
    linarith

/-- A strictly positive, explicit common neighborhood radius for all four
matrix blocks. This is uniform in the center as long as its norm is at most R. -/
theorem exists_block_radius (R : ℝ) (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a c : E) (α : K) (β : E →L[K] K) (D : E →L[K] E),
      ‖a‖ ≤ R → ‖α - 1‖ ≤ δ → ‖β‖ ≤ δ → ‖c - a‖ ≤ δ →
      ‖D - (1 / 4 : K) • ContinuousLinearMap.id K E‖ ≤ δ →
      (∀ z, ‖z‖ ≤ 3 * R → denominator α β z ≠ 0) ∧
      (∀ z, ‖z‖ ≤ 3 * R → ‖error a α β c D z‖ ≤ R / 16) ∧
      (∀ x, ‖x‖ ≤ 3 * R → ∀ y, ‖y‖ ≤ 3 * R →
        ‖error a α β c D x - error a α β c D y‖ ≤ (1 / 12 : ℝ) * ‖x - y‖) := by
  let T := (1 + 3 * R) * (1 + 2 * R)
  have hT : 0 < T := by dsimp [T]; positivity
  let δ := min 1 (min ((R / 32) / T) ((1 / 96) / T))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro a c α β D ha hα hβ hc hD
  apply quantitative_bounds hR.le hδ.le (min_le_left _ _) _ _ ha hα hβ hc hD
  · exact (le_div_iff₀ hT).mp ((min_le_right _ _).trans (min_le_left _ _))
  · exact (le_div_iff₀ hT).mp ((min_le_right _ _).trans (min_le_right _ _))

/-- The actual block linear map whose affine-chart action is `action`. -/
noncomputable def blockLinear (α : K) (β : E →L[K] K) (c : E)
    (D : E →L[K] E) : (K × E) →ₗ[K] (K × E) where
  toFun v := (α * v.1 + β v.2, v.1 • c + D v.2)
  map_add' x y := by
    apply Prod.ext
    · simp; ring
    · simp [add_smul]; abel
  map_smul' r v := by
    apply Prod.ext
    · simp; ring
    · simp [smul_add, smul_smul]

theorem blockLinear_chart (α : K) (β : E →L[K] K) (c : E)
    (D : E →L[K] E) (z : E) (hd : denominator α β z ≠ 0) :
    blockLinear α β c D (1, z) = denominator α β z • (1, action α β c D z) := by
  apply Prod.ext
  · simp [blockLinear, denominator]
  · simp [blockLinear, action, smul_smul, mul_inv_cancel₀ hd]

variable [NormedSpace ℝ E] [IsScalarTower ℝ K E]

theorem action_eq_affine (a : E) (α : K) (β : E →L[K] K) (c : E)
    (D : E →L[K] E) :
    action α β c D = PerturbedAtlas.affine a (error a α β c D) := by
  funext z
  have hq : (1 / 4 : ℝ) • z = (1 / 4 : K) • z := by
    rw [RCLike.real_smul_eq_coe_smul (K := K)]
    norm_num [map_ofNat, one_div]
  simp only [PerturbedAtlas.affine, error, reference, hq]
  abel

/-- Actual block perturbations of affine centers give a contracting atlas.
The cover follows from `PerturbedAtlas.local_preimage`, hence is not assumed.
The common radius works for any alphabet and in particular for finite alphabets. -/
theorem exists_atlas_radius [CompleteSpace E] {ι : Type*} (R : ℝ) (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a c : ι → E) (α : ι → K)
      (β : ι → E →L[K] K) (D : ι → E →L[K] E),
      (∀ i, ‖a i‖ ≤ R) →
      (∀ z, ‖z‖ ≤ R → ∃ i, ‖z - a i‖ ≤ R / 8) →
      (∀ i, ‖α i - 1‖ ≤ δ ∧ ‖β i‖ ≤ δ ∧ ‖c i - a i‖ ≤ δ ∧
        ‖D i - (1 / 4 : K) • ContinuousLinearMap.id K E‖ ≤ δ) →
      (∀ i z, ‖z‖ ≤ 3 * R → denominator (α i) (β i) z ≠ 0) ∧
      (∀ i z, ‖z‖ ≤ 3 * R → ‖action (α i) (β i) (c i) (D i) z‖ ≤ 3 * R) ∧
      (∀ i x, ‖x‖ ≤ 3 * R → ∀ y, ‖y‖ ≤ 3 * R →
        ‖action (α i) (β i) (c i) (D i) x - action (α i) (β i) (c i) (D i) y‖ ≤
          (1 / 3 : ℝ) * ‖x - y‖) ∧
      (∀ z, ‖z‖ ≤ R → ∃ i y, ‖y‖ ≤ R ∧ action (α i) (β i) (c i) (D i) y = z) := by
  obtain ⟨δ, hδ, hb⟩ := exists_block_radius (K := K) (E := E) R hR
  refine ⟨δ, hδ, ?_⟩
  intro a c α β D ha hnet hblocks
  have hbounds i := hb (a i) (c i) (α i) (β i) (D i) (ha i)
    (hblocks i).1 (hblocks i).2.1 (hblocks i).2.2.1 (hblocks i).2.2.2
  have hatlas := PerturbedAtlas.atlas a (fun i => error (a i) (α i) (β i) (c i) (D i))
    R hR.le ha hnet (fun i => (hbounds i).2.1) (fun i => (hbounds i).2.2)
  refine ⟨fun i => (hbounds i).1, ?_, ?_, ?_⟩
  · intro i z hz
    rw [action_eq_affine (a i)]
    exact hatlas.1 i z hz
  · intro i x hx y hy
    rw [action_eq_affine (a i)]
    exact hatlas.2.1 i x hx y hy
  · intro z hz
    obtain ⟨i, y, hy, he⟩ := hatlas.2.2 z hz
    exact ⟨i, y, hy, by rw [action_eq_affine (a i)]; exact he⟩

end AmplitudeNorm.ComplexProjectivePerturbation
