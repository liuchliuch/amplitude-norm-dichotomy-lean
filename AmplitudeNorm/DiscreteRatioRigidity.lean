import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Tactic

/-! Discrete logarithmic ratio rigidity for two-point nonnegative laws. -/
namespace AmplitudeNorm.DiscreteRatioRigidity
open Filter
open scoped Topology

/-- A convergent sequence in a closed discrete set is eventually constant. -/
theorem eventually_eq_of_closed_discrete {S : Set ℝ} [DiscreteTopology S]
    (hS : IsClosed S) {f : ℕ → ℝ} {x : ℝ}
    (hf : ∀ n, f n ∈ S) (hlim : Tendsto f atTop (𝓝 x)) : ∀ᶠ n in atTop, f n = x := by
  have hx : x ∈ S := hS.mem_of_tendsto hlim (Eventually.of_forall hf)
  have ht : Tendsto (fun n => (⟨f n, hf n⟩ : S)) atTop (𝓝 (⟨x, hx⟩ : S)) :=
    tendsto_subtype_rng.mpr hlim
  have he : ∀ᶠ n in atTop, (⟨f n, hf n⟩ : S) = ⟨x, hx⟩ := by
    simpa only [nhds_discrete, tendsto_pure] using ht
  exact he.mono fun n hn => congrArg Subtype.val hn

/-- A positive two-term polynomial remains positive on the geometric sequence. -/
theorem mixture_pos {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hr : 1 < r) (n : ℕ) : 0 < a + b * r ^ n := by
  have hp : 1 ≤ r ^ n := one_le_pow₀ hr.le
  nlinarith

/-- If the high-weight atom is present, successive mixture ratios tend to r. -/
theorem tendsto_mixture_step {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hr : 1 < r) :
    Tendsto (fun n : ℕ => (a + b * r ^ (n + 1)) / (a + b * r ^ n)) atTop (𝓝 r) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have ht : Tendsto (fun n : ℕ => (r⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hr0.le) (inv_lt_one_of_one_lt₀ hr)
  have h := ((ht.const_mul a).add_const (b * r)).div ((ht.const_mul a).add_const b)
    (by simpa using ne_of_gt hb)
  have heq (n : ℕ) : (a + b * r ^ (n + 1)) / (a + b * r ^ n) =
      (a * (r⁻¹) ^ n + b * r) / (a * (r⁻¹) ^ n + b) := by
    rw [inv_pow]
    field_simp
    <;> ring
  simpa only [Pi.div_def, zero_mul, mul_zero, zero_add, mul_div_cancel_left₀ r (ne_of_gt hb), ← heq] using h

theorem exists_mixture_step_limit {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (hr : 1 < r) :
    ∃ c : ℝ, 0 < c ∧ Tendsto
      (fun n : ℕ => (a + b * r ^ (n + 1)) / (a + b * r ^ n)) atTop (𝓝 c) := by
  by_cases hb0 : b = 0
  · subst b
    have ha0 : a ≠ 0 := by linarith
    exact ⟨1, zero_lt_one, by simpa [ha0] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))⟩
  · exact ⟨r, lt_trans zero_lt_one hr, tendsto_mixture_step ha (lt_of_le_of_ne hb (Ne.symm hb0)) hr⟩

/-- Discreteness forces eventual geometric behavior, even when the original ratios
tend to zero or infinity. The logarithmic increments, rather than the logs, converge. -/
theorem eventually_geometric {a₀ b₀ a₁ b₁ r : ℝ}
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (h₀ : 0 < a₀ + b₀) (h₁ : 0 < a₁ + b₁) (hr : 1 < r)
    (D : AddSubgroup ℝ) [DiscreteTopology D.topologicalClosure]
    (hlog : ∀ n : ℕ, Real.log ((a₀ + b₀ * r ^ n) / (a₁ + b₁ * r ^ n)) ∈ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      (a₀ + b₀ * r ^ (n + 1)) * (a₁ + b₁ * r ^ n) =
        c * ((a₀ + b₀ * r ^ n) * (a₁ + b₁ * r ^ (n + 1))) := by
  let R : ℕ → ℝ := fun n => (a₀ + b₀ * r ^ n) / (a₁ + b₁ * r ^ n)
  have hp₀ := mixture_pos ha₀ hb₀ h₀ hr
  have hp₁ := mixture_pos ha₁ hb₁ h₁ hr
  have hp (n : ℕ) : 0 < R n := div_pos (hp₀ n) (hp₁ n)
  obtain ⟨c₀, hc₀, ht₀⟩ := exists_mixture_step_limit ha₀ hb₀ h₀ hr
  obtain ⟨c₁, hc₁, ht₁⟩ := exists_mixture_step_limit ha₁ hb₁ h₁ hr
  have ht : Tendsto (fun n => R (n + 1) / R n) atTop (𝓝 (c₀ / c₁)) := by
    convert ht₀.div ht₁ (ne_of_gt hc₁) using 1
    ext n
    dsimp [R]
    field_simp
  have hl : Tendsto (fun n => Real.log (R (n + 1) / R n)) atTop (𝓝 (Real.log (c₀ / c₁))) :=
    ht.log (ne_of_gt (div_pos hc₀ hc₁))
  have hm (n : ℕ) : Real.log (R (n + 1) / R n) ∈ D.topologicalClosure := by
    rw [Real.log_div (ne_of_gt (hp _)) (ne_of_gt (hp _))]
    exact AddSubgroup.le_topologicalClosure D (D.sub_mem (hlog _) (hlog _))
  have he := eventually_eq_of_closed_discrete (S := (D.topologicalClosure : Set ℝ))
    isClosed_closure hm hl
  refine ⟨c₀ / c₁, div_pos hc₀ hc₁, he.mono ?_⟩
  intro n hn
  have heq : R (n + 1) / R n = c₀ / c₁ :=
    Real.log_injOn_pos (div_pos (hp _) (hp _)) (div_pos hc₀ hc₁) hn
  have hquot : R (n + 1) / R n =
      ((a₀ + b₀ * r ^ (n + 1)) * (a₁ + b₁ * r ^ n)) /
        ((a₀ + b₀ * r ^ n) * (a₁ + b₁ * r ^ (n + 1))) := by
    dsimp [R]
    field_simp
  rw [hquot] at heq
  exact (div_eq_iff (mul_ne_zero (ne_of_gt (hp₀ n)) (ne_of_gt (hp₁ (n + 1))))).mp heq


/-- Elementary three-point polynomial rigidity, with distinct geometric sample points. -/
theorem quadratic_coefficients_zero {p q s x y z : ℝ}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx : p + q * x + s * x ^ 2 = 0)
    (hy : p + q * y + s * y ^ 2 = 0)
    (hz : p + q * z + s * z ^ 2 = 0) : p = 0 ∧ q = 0 ∧ s = 0 := by
  have h₁ : (x - y) * (q + s * (x + y)) = 0 := by nlinarith [hx, hy]
  have h₂ : (y - z) * (q + s * (y + z)) = 0 := by nlinarith [hy, hz]
  have h₁' := (mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr hxy)
  have h₂' := (mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr hyz)
  have h₃ : s * (x - z) = 0 := by nlinarith [h₁', h₂']
  have hs := (mul_eq_zero.mp h₃).resolve_right (sub_ne_zero.mpr hxz)
  subst s
  have hq : q = 0 := by simpa using h₁'
  subst q
  exact ⟨by simpa using hx, rfl, rfl⟩

/-- Eventual geometric ratios force the three polynomial coefficient equations. -/
theorem geometric_coefficients {a₀ b₀ a₁ b₁ r c : ℝ} (hr : 1 < r)
    (h : ∀ᶠ n : ℕ in atTop,
      (a₀ + b₀ * r ^ (n + 1)) * (a₁ + b₁ * r ^ n) =
        c * ((a₀ + b₀ * r ^ n) * (a₁ + b₁ * r ^ (n + 1)))) :
    a₀ * a₁ * (1 - c) = 0 ∧
    (a₀ * b₁ + r * b₀ * a₁ - c * (r * a₀ * b₁ + b₀ * a₁)) = 0 ∧
    r * b₀ * b₁ * (1 - c) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hp (n : ℕ) (hn : N ≤ n) :
      a₀ * a₁ * (1 - c) +
        (a₀ * b₁ + r * b₀ * a₁ - c * (r * a₀ * b₁ + b₀ * a₁)) * r ^ n +
        (r * b₀ * b₁ * (1 - c)) * (r ^ n) ^ 2 = 0 := by
    have hh := hN n hn
    rw [pow_succ] at hh
    nlinarith [hh]
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hxy : r ^ N < r ^ (N + 1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos hr0 N) hr
  have hyz : r ^ (N + 1) < r ^ (N + 2) := by
    rw [show N + 2 = (N + 1) + 1 by omega, pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos hr0 (N + 1)) hr
  exact quadratic_coefficients_zero (ne_of_lt hxy) (ne_of_lt hyz)
    (ne_of_lt (lt_trans hxy hyz)) (hp N le_rfl) (hp (N + 1) (by omega)) (hp (N + 2) (by omega))

/-- Discrete logarithmic closure forces equal normalized Bernoulli laws or opposite
point masses. No hypothesis that r itself belongs to the ratio subgroup is needed. -/
theorem bernoulli_same_or_opposite {a₀ b₀ a₁ b₁ r : ℝ}
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (h₀ : 0 < a₀ + b₀) (h₁ : 0 < a₁ + b₁) (hr : 1 < r)
    (D : AddSubgroup ℝ) [DiscreteTopology D.topologicalClosure]
    (hlog : ∀ n : ℕ, Real.log ((a₀ + b₀ * r ^ n) / (a₁ + b₁ * r ^ n)) ∈ D) :
    (a₀ / (a₀ + b₀) = a₁ / (a₁ + b₁) ∧ b₀ / (a₀ + b₀) = b₁ / (a₁ + b₁)) ∨
      (b₀ = 0 ∧ a₁ = 0) ∨ (a₀ = 0 ∧ b₁ = 0) := by
  obtain ⟨c, hc, he⟩ := eventually_geometric ha₀ hb₀ ha₁ hb₁ h₀ h₁ hr D hlog
  obtain ⟨hA, hB, hC⟩ := geometric_coefficients hr he
  by_cases hc1 : c = 1
  · subst c
    have hd : (r - 1) * (b₀ * a₁ - a₀ * b₁) = 0 := by nlinarith [hB]
    have hd' := (mul_eq_zero.mp hd).resolve_left (by linarith : r - 1 ≠ 0)
    left
    constructor
    · apply (div_eq_div_iff (ne_of_gt h₀) (ne_of_gt h₁)).mpr
      nlinarith [hd']
    · apply (div_eq_div_iff (ne_of_gt h₀) (ne_of_gt h₁)).mpr
      nlinarith [hd']
  · have hnc : 1 - c ≠ 0 := by intro h; apply hc1; linarith
    have hAA := (mul_eq_zero.mp hA).resolve_right hnc
    have hBB : b₀ * b₁ = 0 := by
      have hh := (mul_eq_zero.mp hC).resolve_right hnc
      have hr0 : r ≠ 0 := by linarith
      exact (mul_eq_zero.mp (show r * (b₀ * b₁) = 0 by nlinarith [hh])).resolve_left hr0
    rcases mul_eq_zero.mp hAA with ha | ha <;> rcases mul_eq_zero.mp hBB with hb | hb
    · exfalso; linarith
    · exact Or.inr (Or.inr ⟨ha, hb⟩)
    · exact Or.inr (Or.inl ⟨hb, ha⟩)
    · exfalso; linarith

/-- The logarithms of a multiplicative subgroup of nonzero real numbers. -/
def logSubgroup (A : Subgroup ℝˣ) : AddSubgroup ℝ where
  carrier := {x | ∃ u ∈ A, Real.log (u : ℝ) = x}
  zero_mem' := ⟨1, A.one_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u * v, A.mul_mem hu hv, by simp [Real.log_mul (Units.ne_zero u) (Units.ne_zero v)]⟩
  neg_mem' := by
    rintro x ⟨u, hu, rfl⟩
    exact ⟨u⁻¹, A.inv_mem hu, by simp⟩

/-- Multiplicative-subgroup formulation matching the positive-diagonal-filter argument. -/
theorem bernoulli_rigidity_of_multiplicative_ratios {a₀ b₀ a₁ b₁ r : ℝ}
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (h₀ : 0 < a₀ + b₀) (h₁ : 0 < a₁ + b₁) (hr : 1 < r)
    (A : Subgroup ℝˣ) [DiscreteTopology (logSubgroup A).topologicalClosure]
    (hratio : ∀ n : ℕ, ∃ u ∈ A,
      (u : ℝ) = (a₀ + b₀ * r ^ n) / (a₁ + b₁ * r ^ n)) :
    (a₀ / (a₀ + b₀) = a₁ / (a₁ + b₁) ∧ b₀ / (a₀ + b₀) = b₁ / (a₁ + b₁)) ∨
      (b₀ = 0 ∧ a₁ = 0) ∨ (a₀ = 0 ∧ b₁ = 0) := by
  apply bernoulli_same_or_opposite ha₀ hb₀ ha₁ hb₁ h₀ h₁ hr (logSubgroup A)
  intro n
  obtain ⟨u, hu, he⟩ := hratio n
  exact ⟨u, hu, congrArg Real.log he⟩

/-- The same rigidity needs only positive powers, exactly as in the filter argument. -/
theorem bernoulli_same_or_opposite_positive_powers {a₀ b₀ a₁ b₁ r : ℝ}
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (h₀ : 0 < a₀ + b₀) (h₁ : 0 < a₁ + b₁) (hr : 1 < r)
    (D : AddSubgroup ℝ) [DiscreteTopology D.topologicalClosure]
    (hlog : ∀ n : ℕ, 1 ≤ n → Real.log ((a₀ + b₀ * r ^ n) / (a₁ + b₁ * r ^ n)) ∈ D) :
    (a₀ / (a₀ + b₀) = a₁ / (a₁ + b₁) ∧ b₀ / (a₀ + b₀) = b₁ / (a₁ + b₁)) ∨
      (b₀ = 0 ∧ a₁ = 0) ∨ (a₀ = 0 ∧ b₁ = 0) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hs₀ : 0 < a₀ + b₀ * r := by nlinarith
  have hs₁ : 0 < a₁ + b₁ * r := by nlinarith
  have hh := bernoulli_same_or_opposite ha₀ (mul_nonneg hb₀ hr0.le)
    ha₁ (mul_nonneg hb₁ hr0.le) hs₀ hs₁ hr D
    (fun n => by simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hlog (n + 1) (by omega))
  rcases hh with ⟨he, _⟩ | ⟨hb, ha⟩ | ⟨ha, hb⟩
  · have he' := (div_eq_div_iff (ne_of_gt hs₀) (ne_of_gt hs₁)).mp he
    have hz : (a₀ * b₁ - a₁ * b₀) * r = 0 := by nlinarith [he']
    have hdet := (mul_eq_zero.mp hz).resolve_right (ne_of_gt hr0)
    left
    constructor <;> apply (div_eq_div_iff (ne_of_gt h₀) (ne_of_gt h₁)).mpr <;> nlinarith [hdet]
  · exact Or.inr (Or.inl ⟨(mul_eq_zero.mp hb).resolve_right (ne_of_gt hr0), ha⟩)
  · exact Or.inr (Or.inr ⟨ha, (mul_eq_zero.mp hb).resolve_right (ne_of_gt hr0)⟩)

theorem mixture_pos_of_pos {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (hr : 0 < r) (n : ℕ) : 0 < a + b * r ^ n := by
  have hp := pow_pos hr n
  by_cases hb0 : b = 0
  · simpa [hb0] using hab
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    exact add_pos_of_nonneg_of_pos ha (mul_pos hbpos hp)

/-- Label symmetry handles any positive nonunit ratio. For r<1, only the algebraic
proof uses r⁻¹; no inverse filter is requested or constructed. -/
theorem bernoulli_rigidity_positive_ne_one {a₀ b₀ a₁ b₁ r : ℝ}
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (h₀ : 0 < a₀ + b₀) (h₁ : 0 < a₁ + b₁) (hr : 0 < r) (hrne : r ≠ 1)
    (D : AddSubgroup ℝ) [DiscreteTopology D.topologicalClosure]
    (hlog : ∀ n : ℕ, Real.log ((a₀ + b₀ * r ^ n) / (a₁ + b₁ * r ^ n)) ∈ D) :
    (a₀ / (a₀ + b₀) = a₁ / (a₁ + b₁) ∧ b₀ / (a₀ + b₀) = b₁ / (a₁ + b₁)) ∨
      (b₀ = 0 ∧ a₁ = 0) ∨ (a₀ = 0 ∧ b₁ = 0) := by
  by_cases hlarge : 1 < r
  · exact bernoulli_same_or_opposite ha₀ hb₀ ha₁ hb₁ h₀ h₁ hlarge D hlog
  · have hsmall : r < 1 := by rcases lt_or_eq_of_le (le_of_not_gt hlarge) with h | h; exact h; exact (hrne h).elim
    have hinv : 1 < r⁻¹ := (one_lt_inv₀ hr).mpr hsmall
    have hh := bernoulli_same_or_opposite hb₀ ha₀ hb₁ ha₁
      (by simpa [add_comm] using h₀) (by simpa [add_comm] using h₁) hinv D
      (fun n => by
        have heq : (b₀ + a₀ * (r⁻¹) ^ n) / (b₁ + a₁ * (r⁻¹) ^ n) =
            (a₀ + b₀ * r ^ n) / (a₁ + b₁ * r ^ n) := by
          rw [inv_pow]
          field_simp
          <;> ring
        rw [heq]
        exact hlog n)
    rcases hh with ⟨hA,hB⟩ | h | h
    · exact Or.inl ⟨by simpa [add_comm] using hB, by simpa [add_comm] using hA⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

end AmplitudeNorm.DiscreteRatioRigidity
