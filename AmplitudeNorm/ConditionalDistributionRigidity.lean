import AmplitudeNorm.DiscreteRatioRigidity

/-! Finite-law prefix rigidity from the discrete-ratio restriction.
The events are actual finite subsets and their probabilities are finite sums. -/
namespace AmplitudeNorm.ConditionalDistributionRigidity
open AmplitudeNorm.DiscreteRatioRigidity
open scoped BigOperators
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- A normalized finite probability law with real-valued nonnegative weights. -/
structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

def FiniteLaw.mass (μ : FiniteLaw Ω) (E : Finset Ω) : ℝ := ∑ x ∈ E, μ.weight x

@[simp] theorem FiniteLaw.mass_univ (μ : FiniteLaw Ω) : μ.mass Finset.univ = 1 := μ.total

theorem FiniteLaw.mass_nonneg (μ : FiniteLaw Ω) (E : Finset Ω) : 0 ≤ μ.mass E :=
  Finset.sum_nonneg fun x _ => μ.nonneg x

theorem FiniteLaw.mass_mono (μ : FiniteLaw Ω) {E F : Finset Ω} (h : E ⊆ F) : μ.mass E ≤ μ.mass F :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => μ.nonneg x)

theorem FiniteLaw.mass_split (μ : FiniteLaw Ω) {E F : Finset Ω} (h : F ⊆ E) :
    μ.mass F + μ.mass (E \ F) = μ.mass E := by
  simpa only [mass, add_comm] using (Finset.sum_sdiff (f := μ.weight) h)

/-- Equality of the selected conditional probability, or opposite deterministic outcomes. -/
def SameOrOpposite (p q : ℝ) : Prop := p = q ∨ (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)

/-- Common positive success excludes either opposite deterministic alternative. -/
theorem same_of_positive {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : SameOrOpposite p q) : p = q := by
  rcases h with h | ⟨h, _⟩ | ⟨_, h⟩
  · exact h
  · exact (ne_of_gt hp h).elim
  · exact (ne_of_gt hq h).elim

/-- Chain-rule rigidity: a common positive postselection prefix has the same
success probability under both input laws. -/
theorem common_prefix_mass_eq (μ₀ μ₁ : FiniteLaw Ω) (E : ℕ → Finset Ω)
    (hE : Antitone E) (hinit : E 0 = Finset.univ) (m : ℕ)
    (hp₀ : 0 < μ₀.mass (E m)) (hp₁ : 0 < μ₁.mass (E m))
    (hrule : ∀ k < m, 0 < μ₀.mass (E k) → 0 < μ₁.mass (E k) →
      SameOrOpposite (μ₀.mass (E (k + 1)) / μ₀.mass (E k))
        (μ₁.mass (E (k + 1)) / μ₁.mass (E k))) :
    μ₀.mass (E m) = μ₁.mass (E m) := by
  have hpos₀ (k : ℕ) (hk : k ≤ m) : 0 < μ₀.mass (E k) :=
    lt_of_lt_of_le hp₀ (μ₀.mass_mono (hE hk))
  have hpos₁ (k : ℕ) (hk : k ≤ m) : 0 < μ₁.mass (E k) :=
    lt_of_lt_of_le hp₁ (μ₁.mass_mono (hE hk))
  have heq : ∀ k ≤ m, μ₀.mass (E k) = μ₁.mass (E k) := by
    intro k
    induction k with
    | zero => intro _; simp [hinit]
    | succ k ih =>
      intro hk
      have hk' : k < m := by omega
      have hp0 := hpos₀ k (by omega)
      have hp1 := hpos₁ k (by omega)
      have hc := same_of_positive
        (div_pos (hpos₀ (k + 1) hk) hp0) (div_pos (hpos₁ (k + 1) hk) hp1)
        (hrule k hk' hp0 hp1)
      rw [ih (by omega)] at hc
      exact (div_left_inj' (ne_of_gt hp1)).mp hc
  exact heq m le_rfl

/-- The conditional restriction is derived from logarithmic discreteness, not assumed. -/
theorem conditional_rule_of_discrete_ratios {a₀ b₀ a₁ b₁ r : ℝ}
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (h₀ : 0 < a₀ + b₀) (h₁ : 0 < a₁ + b₁) (hr : 1 < r)
    (D : AddSubgroup ℝ) [DiscreteTopology D.topologicalClosure]
    (hlog : ∀ n : ℕ, 1 ≤ n → Real.log ((a₀ + b₀ * r ^ n) / (a₁ + b₁ * r ^ n)) ∈ D) :
    SameOrOpposite (a₀ / (a₀ + b₀)) (a₁ / (a₁ + b₁)) := by
  rcases bernoulli_same_or_opposite_positive_powers ha₀ hb₀ ha₁ hb₁ h₀ h₁ hr D hlog with h | h | h
  · exact Or.inl h.1
  · rcases h with ⟨hb, ha⟩
    have ha₀' : a₀ ≠ 0 := by linarith
    exact Or.inr (Or.inr ⟨by simp [hb, ha₀'], by simp [ha]⟩)
  · rcases h with ⟨ha, hb⟩
    have ha₁' : a₁ ≠ 0 := by linarith
    exact Or.inr (Or.inl ⟨by simp [ha], by simp [hb, ha₁']⟩)

/-- Full scalar/probability bridge: discrete logarithmic gadget ratios on each
prefix force equal common postselection success probabilities. -/
theorem common_prefix_mass_eq_of_discrete_ratios (μ₀ μ₁ : FiniteLaw Ω)
    (E : ℕ → Finset Ω) (hE : Antitone E) (hinit : E 0 = Finset.univ) (m : ℕ)
    (hp₀ : 0 < μ₀.mass (E m)) (hp₁ : 0 < μ₁.mass (E m))
    {r : ℝ} (hr : 1 < r) (D : AddSubgroup ℝ) [DiscreteTopology D.topologicalClosure]
    (hlog : ∀ k < m, ∀ n : ℕ, 1 ≤ n →
      Real.log ((μ₀.mass (E (k + 1)) + μ₀.mass (E k \ E (k + 1)) * r ^ n) /
        (μ₁.mass (E (k + 1)) + μ₁.mass (E k \ E (k + 1)) * r ^ n)) ∈ D) :
    μ₀.mass (E m) = μ₁.mass (E m) := by
  apply common_prefix_mass_eq μ₀ μ₁ E hE hinit m hp₀ hp₁
  intro k hk hp0 hp1
  have hs₀ := μ₀.mass_split (hE (Nat.le_succ k))
  have hs₁ := μ₁.mass_split (hE (Nat.le_succ k))
  have h := conditional_rule_of_discrete_ratios
    (μ₀.mass_nonneg _) (μ₀.mass_nonneg _) (μ₁.mass_nonneg _) (μ₁.mass_nonneg _)
    (by rw [hs₀]; exact hp0) (by rw [hs₁]; exact hp1) hr D (hlog k hk)
  simpa only [hs₀, hs₁] using h

/-- An unequal pair of positive diagonal amplitudes contradicts the derived prefix
success equality when the selected unary has no cross entries. The scalar is shared. -/
theorem positive_diagonal_contradiction (p₀ p₁ c d₀ d₁ : ℝ)
    (hprob : p₀ = p₁) (hc : 0 < c) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁)
    (he₀ : p₀ = c * d₀ ^ 2) (he₁ : p₁ = c * d₁ ^ 2) (hne : d₀ ≠ d₁) : False := by
  have hs : d₀ ^ 2 = d₁ ^ 2 := by nlinarith
  apply hne
  nlinarith

/-- An unequal positive diagonal selected unary rules out discrete log-ratio closure,
once the actual filtered-gadget ratios have been supplied. -/
theorem no_discrete_ratios_of_unequal_diagonal (μ₀ μ₁ : FiniteLaw Ω)
    (E : ℕ → Finset Ω) (hE : Antitone E) (hinit : E 0 = Finset.univ) (m : ℕ)
    {r c d₀ d₁ : ℝ} (hr : 1 < r) (hc : 0 < c) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁)
    (hne : d₀ ≠ d₁) (he₀ : μ₀.mass (E m) = c * d₀ ^ 2)
    (he₁ : μ₁.mass (E m) = c * d₁ ^ 2)
    (D : AddSubgroup ℝ) [DiscreteTopology D.topologicalClosure]
    (hlog : ∀ k < m, ∀ n : ℕ, 1 ≤ n →
      Real.log ((μ₀.mass (E (k + 1)) + μ₀.mass (E k \ E (k + 1)) * r ^ n) /
        (μ₁.mass (E (k + 1)) + μ₁.mass (E k \ E (k + 1)) * r ^ n)) ∈ D) : False := by
  have hp₀ : 0 < μ₀.mass (E m) := by rw [he₀]; positivity
  have hp₁ : 0 < μ₁.mass (E m) := by rw [he₁]; positivity
  have hsame := common_prefix_mass_eq_of_discrete_ratios μ₀ μ₁ E hE hinit m hp₀ hp₁ hr D hlog
  exact positive_diagonal_contradiction _ _ c d₀ d₁ hsame hc hd₀ hd₁ he₀ he₁ hne

end AmplitudeNorm.ConditionalDistributionRigidity
