import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! Terminating precision search with a purely rational predicate. The chosen
precision depends on the variable rational error budget and a positive rational
margin, not an oracle for real comparison. Polynomial runtime is separate. -/
namespace AmplitudeNorm.RationalPrecision

theorem exists_precision (C δ : ℚ) (hδ : 0 < δ) :
    ∃ k : ℕ, C / (2 : ℚ)^k < δ := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / δ) (by norm_num : (1 : ℚ) < 2)
  refine ⟨k, (div_lt_iff₀ (by positivity)).2 ?_⟩
  have h := (div_lt_iff₀ hδ).mp hk
  linarith

def precision (C δ : ℚ) (hδ : 0 < δ) : ℕ := Nat.find (exists_precision C δ hδ)

theorem precision_correct (C δ : ℚ) (hδ : 0 < δ) :
    C / (2 : ℚ)^(precision C δ hδ) < δ := Nat.find_spec (exists_precision C δ hδ)

theorem precision_real (C δ : ℚ) (hδ : 0 < δ) :
    (C : ℝ) / (2 : ℝ)^(precision C δ hδ) < (δ : ℝ) := by
  exact_mod_cast precision_correct C δ hδ

/-- Squared error budgets retain geometric decay if the rational approximants
have a fixed coordinate-dependent magnitude bound. -/
theorem square_budget {W B r : ℚ} {k : ℕ}
    (hW : 0 ≤ W) (hB : |r| ≤ B) :
    (W / (2 : ℚ)^k) * (2 * |r| + W / (2 : ℚ)^k) ≤
      (W * (2 * B + W)) / (2 : ℚ)^k := by
  have hp : (1 : ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have he : W / (2 : ℚ)^k ≤ W := (div_le_self hW hp)
  have hnon : 0 ≤ W / (2 : ℚ)^k := by positivity
  calc
    _ ≤ (W / (2 : ℚ)^k) * (2 * B + W) :=
      mul_le_mul_of_nonneg_left (by linarith) hnon
    _ = _ := by ring

end AmplitudeNorm.RationalPrecision
