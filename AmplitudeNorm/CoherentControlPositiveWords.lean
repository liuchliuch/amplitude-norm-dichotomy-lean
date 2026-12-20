import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas

/-! Positive words in two opposing directions acquire inverses in genuine
closure. Dirichlet approximation handles rational and irrational ratios at once;
no subtraction or inverse is inserted into the word language. -/
namespace AmplitudeNorm.CoherentControl
open Set

/-- Arbitrarily small relations with both coefficients strictly positive.
The integers returned by Dirichlet are shown positive before conversion to naturals. -/
theorem positive_near_relation (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ |(m : ℝ) * a - (n : ℝ) * b| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min (div_pos hε hb) (div_pos ha hb))
  have hbound : 1 / ((N + 1 : ℕ) + 1 : ℝ) < min (ε / b) (a / b) := by
    apply lt_of_le_of_lt ?_ hN
    apply one_div_le_one_div_of_le
    · positivity
    · push_cast
      linarith
  obtain ⟨j, k, hk, _, herr⟩ := Real.exists_int_int_abs_mul_sub_le (a / b)
    (show 0 < N + 1 by omega)
  have hsmall : |(k : ℝ) * (a / b) - (j : ℝ)| < min (ε / b) (a / b) :=
    herr.trans_lt hbound
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hj : 0 < j := by
    have hpos : 0 < (j : ℝ) := by
      have hh := (abs_lt.mp (hsmall.trans_le (min_le_right _ _))).2
      nlinarith [div_pos ha hb]
    exact_mod_cast hpos
  refine ⟨k.toNat, j.toNat, (by omega), (by omega), ?_⟩
  have he : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk.le
  have hj' : ((j.toNat : ℕ) : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hj.le
  rw [he, hj']
  have hmul := mul_lt_mul_of_pos_right (hsmall.trans_le (min_le_left _ _)) hb
  have heq : |(k : ℝ) * a - (j : ℝ) * b| = |(k : ℝ) * (a / b) - (j : ℝ)| * b := by
    calc
      _ = |((k : ℝ) * (a / b) - (j : ℝ)) * b| := by
        congr 1
        field_simp
      _ = _ := by rw [abs_mul, abs_of_pos hb]
  rw [heq]
  simpa only [div_mul_cancel₀ _ (ne_of_gt hb)] using hmul

/-- The inverse of the positive generator is approached by positive words
with one occurrence of that generator removed from a near-identity relation. -/
theorem neg_pos_mem_closed_addSubmonoid (S : AddSubmonoid ℝ) (hS : IsClosed (S : Set ℝ))
    {a b : ℝ} (ha : 0 < a) (hb : b < 0) (haS : a ∈ S) (hbS : b ∈ S) :
    -a ∈ S := by
  change -a ∈ (S : Set ℝ)
  rw [← hS.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨m, n, hm, hn, herr⟩ := positive_near_relation a (-b) ha (neg_pos.mpr hb) hε
  refine ⟨(m - 1) • a + n • b, S.add_mem (S.nsmul_mem haS _) (S.nsmul_mem hbS _), ?_⟩
  have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [dist_comm]
  simpa only [Real.dist_eq, nsmul_eq_mul, hm1] using
    (show |((m : ℝ) - 1) * a + (n : ℝ) * b - -a| < ε by
      convert herr using 1 <;> congr 1 <;> ring)

/-- A closed additive semigroup containing an opposing positive/negative pair
contains both inverse directions. This is derived, not assumed as subgroup closure. -/
theorem opposing_generators_have_negatives (S : AddSubmonoid ℝ)
    (hS : IsClosed (S : Set ℝ)) {a b : ℝ}
    (ha : 0 < a) (hb : b < 0) (haS : a ∈ S) (hbS : b ∈ S) :
    -a ∈ S ∧ -b ∈ S := by
  refine ⟨neg_pos_mem_closed_addSubmonoid S hS ha hb haS hbS, ?_⟩
  let negHom : ℝ →+ ℝ :=
    { toFun := fun x => -x
      map_zero' := neg_zero
      map_add' := fun _ _ => neg_add _ _ }
  let N : AddSubmonoid ℝ := S.comap negHom
  have hN : IsClosed (N : Set ℝ) := hS.preimage continuous_neg
  have hneg := neg_pos_mem_closed_addSubmonoid N hN
    (neg_pos.mpr hb) (neg_neg_of_pos ha)
    (show -b ∈ N by change -(-b) ∈ S; simpa only [neg_neg] using hbS)
    (show -a ∈ N by change -(-a) ∈ S; simpa only [neg_neg] using haS)
  change -(-(-b)) ∈ S at hneg
  simpa only [neg_neg] using hneg

/-- Continuous one-parameter multiplicative families inherit these inverse
limits inside any closed forward semigroup containing the two opposing letters. -/
theorem opposing_flow_inverse_mem {A : Type*} [Monoid A] [TopologicalSpace A]
    (S : Submonoid A) (hS : IsClosed (S : Set A))
    (f : ℝ → A) (hf : Continuous f) (hf0 : f 0 = 1)
    (hfadd : ∀ x y, f (x + y) = f x * f y)
    {a b : ℝ} (ha : 0 < a) (hb : b < 0) (haS : f a ∈ S) (hbS : f b ∈ S) :
    f (-a) ∈ S ∧ f (-b) ∈ S := by
  let K : AddSubmonoid ℝ :=
    { carrier := f ⁻¹' S
      zero_mem' := by simp [hf0]
      add_mem' := by
        intro x y hx hy
        change f (x + y) ∈ S
        rw [hfadd]
        exact S.mul_mem hx hy }
  exact opposing_generators_have_negatives K (hS.preimage hf) ha hb haS hbS

end AmplitudeNorm.CoherentControl
