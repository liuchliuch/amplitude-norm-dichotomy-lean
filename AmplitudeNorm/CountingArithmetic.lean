import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# Arithmetic underlying the counting interval reduction

These lemmas verify the numerical portion of the counting-transfer proof.
They do not assert circuit realizability, efficient scalar evaluation, or a
complexity-theoretic hardness theorem. Those are separate obligations.
-/

namespace AmplitudeNorm.CountingArithmetic

/-- A nontrivial integer interval admits the shift used in the paper. -/
theorem shifted_integer_bounds (N L U B : ℤ)
    (hL : 0 ≤ L) (hU : U ≤ B) (hNL : L ≤ N) (hNU : N ≤ U)
    (hne : L < U) :
    1 ≤ U - L ∧ -B ≤ L - (U - L) ∧ L - (U - L) ≤ B ∧
      U - L ≤ N - (L - (U - L)) ∧
      N - (L - (U - L)) ≤ 2 * (U - L) := by
  omega

/-- In particular the shift is an allowed one for an n-variable count. -/
theorem shifted_power_bounds (n : ℕ) (N L U : ℤ)
    (hL : 0 ≤ L) (hU : U ≤ (2 : ℤ) ^ n)
    (hNL : L ≤ N) (hNU : N ≤ U) (hne : L < U) :
    -((2 : ℤ) ^ n) ≤ L - (U - L) ∧ L - (U - L) ≤ (2 : ℤ) ^ n ∧
      U - L ≤ N - (L - (U - L)) ∧
      N - (L - (U - L)) ≤ 2 * (U - L) := by
  exact (shifted_integer_bounds N L U (2 ^ n) hL hU hNL hNU hne).2

/-- Additive error cannot turn a positively shifted count into zero. -/
theorem normalized_nonzero (z q W : ℝ) (hW : 1 ≤ W) (hq : W ≤ q)
    (herr : |z - q| ≤ 1 / 64) : 63 / 64 ≤ z ∧ z ≠ 0 := by
  have he := (abs_le.mp herr).1
  constructor
  · linarith
  · intro hz
    linarith

/-- Translating a normalized lower bound back to a positive scale. -/
theorem amplitude_lower_bound (a scale D z : ℝ)
    (hs : 0 < scale) (hD : 0 < D) (hz : z = D * |a| / scale)
    (hpos : 63 / 64 ≤ z) :
    scale * (63 / (64 * D)) ≤ |a| ∧ a ≠ 0 := by
  have hz' : z * scale = D * |a| := by
    rw [hz]
    field_simp [ne_of_gt hs]
  have hl : scale * (63 / 64) ≤ D * |a| := by nlinarith
  constructor
  · have heq : (scale * (63 / (64 * D))) * D = scale * (63 / 64) := by
      field_simp [ne_of_gt hD]
    nlinarith
  · intro ha
    simp only [ha, abs_zero, mul_zero] at hl
    nlinarith

/-- The estimate contains the original count in the stated real interval. -/
theorem estimate_contains_count (N k z r : ℝ)
    (herr : |z - (N - k)| ≤ 1 / 64)
    (hlo : r / (17 / 16) ≤ z) (hhi : z ≤ (17 / 16) * r) :
    k + r / (17 / 16) - 1 / 64 ≤ N ∧
      N ≤ k + (17 / 16) * r + 1 / 64 := by
  obtain ⟨he₁, he₂⟩ := abs_le.mp herr
  constructor <;> linarith

/-- The upper bound on interval width, with all constants evaluated exactly. -/
theorem estimate_width_bound (k z q r W : ℝ)
    (hq : q ≤ 2 * W) (herr : |z - q| ≤ 1 / 64)
    (hlo : r / (17 / 16) ≤ z) :
    (k + (17 / 16) * r + 1 / 64) -
        (k + r / (17 / 16) - 1 / 64) ≤
      33 / 128 * W + 545 / 16384 := by
  have he := (abs_le.mp herr).2
  norm_num at hlo ⊢
  linarith

/-- The strict contraction has a uniform positive margin for W ≥ 1. -/
theorem width_strict_half (W : ℝ) (hW : 1 ≤ W) :
    33 / 128 * W + 545 / 16384 < W / 2 := by
  linarith

/-- Integer outward endpoints, intersected with the previous interval,
contain the integer count and have no larger width than the real interval. -/
theorem rounded_intersection (N L U : ℤ) (lo hi : ℝ)
    (hLN : L ≤ N) (hNU : N ≤ U) (hlo : lo ≤ (N : ℝ))
    (hhi : (N : ℝ) ≤ hi) :
    max L ⌈lo⌉ ≤ N ∧ N ≤ min U ⌊hi⌋ ∧
      ((min U ⌊hi⌋ - max L ⌈lo⌉ : ℤ) : ℝ) ≤ hi - lo := by
  refine ⟨max_le hLN (Int.ceil_le.mpr hlo),
    le_min hNU (Int.le_floor.mpr hhi), ?_⟩
  have h₁ : ((min U ⌊hi⌋ : ℤ) : ℝ) ≤ hi :=
    (Int.cast_le.mpr (min_le_right U ⌊hi⌋)).trans (Int.floor_le hi)
  have h₂ : lo ≤ ((max L ⌈lo⌉ : ℤ) : ℝ) :=
    (Int.le_ceil lo).trans (Int.cast_le.mpr (le_max_right L ⌈lo⌉))
  rw [Int.cast_sub]
  linarith

/-- Strict real halving implies integer halving for the rounded intersection. -/
theorem rounded_width_halves (L U : ℤ) (lo hi : ℝ)
    (hwidth : hi - lo < ((U - L : ℤ) : ℝ) / 2) :
    min U ⌊hi⌋ - max L ⌈lo⌉ ≤ (U - L) / 2 := by
  have h₁ : ((min U ⌊hi⌋ : ℤ) : ℝ) ≤ hi :=
    (Int.cast_le.mpr (min_le_right U ⌊hi⌋)).trans (Int.floor_le hi)
  have h₂ : lo ≤ ((max L ⌈lo⌉ : ℤ) : ℝ) :=
    (Int.le_ceil lo).trans (Int.cast_le.mpr (le_max_right L ⌈lo⌉))
  have hh : (2 : ℝ) * ((min U ⌊hi⌋ : ℤ) - (max L ⌈lo⌉ : ℤ)) <
      (U : ℝ) - (L : ℝ) := by
    push_cast at hwidth
    linarith
  have hh' : 2 * (min U ⌊hi⌋ - max L ⌈lo⌉) < U - L := by exact_mod_cast hh
  omega

/-- Reverse triangle inequality transfers complex amplitude error to norm error.
The target amplitude is nonnegative because the shifted count is positive. -/
theorem complex_normalized_error (a lam : ℂ) (D q : ℝ)
    (hD : 0 < D) (hq : 1 ≤ q)
    (herr : ‖a / lam - ((q / D : ℝ) : ℂ)‖ ≤ 1 / (64 * D)) :
    |D * ‖a‖ / ‖lam‖ - q| ≤ 1 / 64 := by
  have hq0 : 0 ≤ q := by linarith
  have he := (abs_norm_sub_norm_le (a / lam) ((q / D : ℝ) : ℂ)).trans herr
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0,
    abs_of_pos hD] at he
  have hm := mul_le_mul_of_nonneg_left he (le_of_lt hD)
  have hid : D * (‖a‖ / ‖lam‖ - q / D) = D * ‖a‖ / ‖lam‖ - q := by
    field_simp
  have hm' : |D * (‖a‖ / ‖lam‖ - q / D)| ≤ D * (1 / (64 * D)) := by
    simpa only [abs_mul, abs_of_pos hD] using hm
  rw [hid] at hm'
  have hb : D * (1 / (64 * D)) = (1 : ℝ) / 64 := by
    field_simp
  rwa [hb] at hm'

/-- Actual complex query amplitudes and all their tensor-power amplitudes
are nonzero, with the explicit lower bound used by the paper. -/
theorem complex_query_nonzero (a lam : ℂ) (D q : ℝ)
    (hlam : lam ≠ 0) (hD : 0 < D) (hq : 1 ≤ q)
    (herr : ‖a / lam - ((q / D : ℝ) : ℂ)‖ ≤ 1 / (64 * D)) :
    |D * ‖a‖ / ‖lam‖ - q| ≤ 1 / 64 ∧
      ‖lam‖ * 63 / (64 * D) ≤ ‖a‖ ∧ a ≠ 0 ∧ ∀ t : ℕ, a ^ t ≠ 0 := by
  have he := complex_normalized_error a lam D q hD hq herr
  have hp := (normalized_nonzero (D * ‖a‖ / ‖lam‖) q 1 (by norm_num) hq he).1
  have hn : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hb := (amplitude_lower_bound ‖a‖ ‖lam‖ D (D * ‖a‖ / ‖lam‖)
    hn hD (by rw [abs_of_nonneg (norm_nonneg a)]) hp).1
  rw [abs_of_nonneg (norm_nonneg a)] at hb
  have ha : a ≠ 0 := by
    intro ha
    simp only [ha, norm_zero] at hb
    have : 0 < ‖lam‖ * (63 / (64 * D)) := by positivity
    linarith
  refine ⟨he, ?_, ha, fun t => pow_ne_zero t ha⟩
  simpa only [mul_div_assoc] using hb

/-- The requested precision s = n + 7 has exactly the claimed normalization. -/
theorem counting_precision_identity (n : ℕ) :
    1 / (2 : ℝ) ^ (n + 7) = 1 / (64 * (2 : ℝ) ^ (n + 1)) := by
  congr 1
  simp only [pow_add]
  norm_num
  ring

end AmplitudeNorm.CountingArithmetic
