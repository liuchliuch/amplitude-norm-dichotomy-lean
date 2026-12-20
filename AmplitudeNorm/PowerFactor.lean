import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# The approximation factor after replication

The tensor power uses a polynomial number of copies. One extra gate
ensures that even an empty source circuit gives a positive gate count.
-/

namespace AmplitudeNorm.Amplification

/-- The multiplicative factor for a circuit of size `m`. -/
noncomputable def factor (ε : ℝ) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ ((m : ℝ) ^ (1 - ε))

theorem factor_pos (ε : ℝ) (m : ℕ) : 0 < factor ε m :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem two_le_factor {ε : ℝ} {m : ℕ} (hε : ε < 1) (hm : 1 ≤ m) :
    2 ≤ factor ε m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact Real.self_le_rpow_of_one_le (by norm_num)
    (Real.one_le_rpow hm' (sub_nonneg.mpr hε.le))

theorem exists_degree {ε : ℝ} (hε : 0 < ε) : ∃ d : ℕ, 1 ≤ (d : ℝ) * ε := by
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / ε)
  exact ⟨d, (div_le_iff₀ hε).mp hd.le⟩

/-- For `t = (m + 1) ^ d` copies and one padding gate, the oracle may err
by a factor of at most `2^t`. The degree `d` is fixed independently of `m`. -/
theorem factor_le_pow {ε : ℝ} {d : ℕ} (hε : 0 < ε) (hε' : ε < 1)
    (hd : 1 ≤ (d : ℝ) * ε) (m : ℕ) :
    factor ε (m * (m + 1) ^ d + 1) ≤ (2 : ℝ) ^ ((m + 1) ^ d) := by
  have hsize : m * (m + 1) ^ d + 1 ≤ (m + 1) ^ (d + 1) := by
    rw [pow_succ, mul_comm _ (m + 1), add_mul, one_mul]
    exact Nat.add_le_add_left (one_le_pow₀ (by omega)) _
  have hx : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  unfold factor
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hsize)
    (sub_nonneg.mpr hε'.le)).trans ?_
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hx),
    ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hx
  push_cast
  linarith

end AmplitudeNorm.Amplification
