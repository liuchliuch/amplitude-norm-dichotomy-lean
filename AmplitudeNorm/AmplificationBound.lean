import AmplitudeNorm.CoarseRoot
import AmplitudeNorm.PhysicalModel
import AmplitudeNorm.PowerFactor

/-!
# Recovering a magnitude from a replicated circuit

An extra one-gate circuit supplies a fixed, nonzero amplitude `b`.
The same postprocessing works for a magnitude answer (`e = 1`) and a
probability answer (`e = 2`).
-/

namespace AmplitudeNorm.Amplification

/-- A fixed factor accounting for the root estimate, the oracle error
and the padding amplitude. -/
noncomputable def rootFactor (b : ℂ) : ℝ := 8 * max 1 (max ‖b‖ ‖b‖⁻¹)

theorem one_lt_rootFactor (b : ℂ) : 1 < rootFactor b := by
  unfold rootFactor
  linarith [le_max_left (1 : ℝ) (max ‖b‖ ‖b‖⁻¹)]

/-- An oracle distortion of at most `2^t` costs a factor of at most two
after extracting an `(e * t)`-th root. The rational estimator costs a
further factor of four, independently of the source circuit. -/
theorem coarseRoot_normApprox {ε : ℝ} {m t e : ℕ} {a b : ℂ} {z : ℚ}
    (ht : 0 < t) (he : 0 < e) (hb : b ≠ 0)
    (hf : factor ε (m * t + 1) ≤ (2 : ℝ) ^ t) (hz : 0 < z)
    (hlo : ‖a ^ t * b‖ ^ e / factor ε (m * t + 1) ≤ (z : ℝ))
    (hhi : (z : ℝ) ≤ factor ε (m * t + 1) * ‖a ^ t * b‖ ^ e) :
    NormApprox (rootFactor b) a (coarseRoot (e * t) z) := by
  let B := max 1 (max ‖b‖ ‖b‖⁻¹)
  have hB : 1 ≤ B := le_max_left _ _
  have hB0 := zero_lt_one.trans_le hB
  have hb0 := norm_pos_iff.mpr hb
  have hn := Nat.mul_pos he ht
  have hnorm : ‖a ^ t * b‖ ^ e = ‖a‖ ^ (e * t) * ‖b‖ ^ e := by
    rw [norm_mul, norm_pow, mul_pow, pow_mul']
  rw [hnorm] at hlo hhi
  have hcost (x : ℝ) (hx : 0 ≤ x) (hxb : x ≤ B) :
      factor ε (m * t + 1) * x ^ e ≤ (2 * B) ^ (e * t) := by
    rw [mul_pow]
    exact mul_le_mul
      (hf.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left t he)))
      ((pow_le_pow_left₀ hx hxb e).trans (pow_le_pow_right₀ hB (Nat.le_mul_of_pos_right e ht)))
      (pow_nonneg hx _) (by positivity)
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have hl : (‖a‖ / (2 * B)) ^ (e * t) ≤ (z : ℝ) := by
    rw [div_pow]
    apply (div_le_iff₀ (by positivity)).mpr
    have h := (div_le_iff₀ (factor_pos ε _)).mp hlo
    calc
      ‖a‖ ^ (e * t) = ‖a‖ ^ (e * t) * ‖b‖ ^ e * (‖b‖⁻¹) ^ e := by
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hb0.ne', one_pow, mul_one]
      _ ≤ (z : ℝ) * factor ε (m * t + 1) * (‖b‖⁻¹) ^ e :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hcost _ (inv_pos.mpr hb0).le (le_max_of_le_right (le_max_right _ _))) hz'.le
  have hu : (z : ℝ) ≤ (2 * B * ‖a‖) ^ (e * t) := by
    rw [mul_pow]
    rw [mul_comm (‖a‖ ^ (e * t)), ← mul_assoc] at hhi
    exact hhi.trans (mul_le_mul_of_nonneg_right
      (hcost _ hb0.le (le_max_of_le_right (le_max_left _ _))) (by positivity))
  obtain ⟨hr, hrlo, hrhi⟩ := coarseRoot_bounds (e * t) z hn hz
  have hr' : (0 : ℝ) < coarseRoot (e * t) z := by exact_mod_cast hr
  refine ⟨hr.le, fun _ => ⟨?_, ?_⟩⟩
  · have h := (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn.ne').mp (hl.trans hrhi)
    change ‖a‖ / (8 * B) ≤ _
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  · have h := (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn.ne').mp (hrlo.trans hu)
    change _ ≤ 8 * B * ‖a‖
    linarith

end AmplitudeNorm.Amplification
