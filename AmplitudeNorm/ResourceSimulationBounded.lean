import AmplitudeNorm.ResourceSimulationError

/-! Whole-network precision with dimension-dependent target norms. This permits
honest exponential-in-width lifting losses while retaining polynomially many
precision bits. -/
noncomputable section
namespace AmplitudeNorm.ResourceSimulationError

def Network.Bounded {G : Library} {m n : ℕ} (B ε : ℝ) : Network G m n → Prop
  | .nil _ => True
  | .cons s r => s.scalar ≠ 0 ∧ ‖s.target‖ ≤ B ∧
      ‖s.normalized-s.target‖ ≤ ε ∧ r.Bounded B ε

theorem Network.bounded_scalar_ne_zero {G : Library} {m n : ℕ}
    (N : Network G m n) (B ε : ℝ) (h : N.Bounded B ε) : N.scalar ≠ 0 := by
  induction N with
  | nil _ => exact one_ne_zero
  | cons s r ih => exact mul_ne_zero (ih h.2.2.2) h.1

theorem Stage.bounded_normalized_norm {G : Library} {m n : ℕ} (s : Stage G m n)
    (B ε : ℝ) (he : ε ≤ 1) (ht : ‖s.target‖ ≤ B) (herr : ‖s.normalized-s.target‖ ≤ ε) :
    ‖s.normalized‖ ≤ B+1 := by
  have hn : ‖s.normalized‖ ≤ ‖s.normalized-s.target‖+‖s.target‖ := by
    simpa only [sub_add_cancel] using norm_add_le (s.normalized-s.target) s.target
  linarith

theorem Network.bounded_normalized_norm {G : Library} {m n : ℕ} (N : Network G m n)
    (B ε : ℝ) (hB : 0 ≤ B) (he : ε ≤ 1) (h : N.Bounded B ε) :
    ‖N.normalized‖ ≤ (B+1)^N.length := by
  induction N with
  | nil n => simpa only [Network.normalized_nil, Network.length, pow_zero] using
      (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℂ (Space n)‖ ≤ 1)
  | cons s r ih =>
    rw [Network.normalized_cons]
    calc
      _ ≤ ‖r.normalized‖*‖s.normalized‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (B+1)^r.length*(B+1) := mul_le_mul (ih h.2.2.2)
        (s.bounded_normalized_norm B ε he h.2.1 h.2.2.1) (norm_nonneg _) (by positivity)
      _ = (B+1)^(Network.cons s r).length := by simp [Network.length, pow_succ]

/-- Uniform rectangular telescoping with an explicit common ideal norm bound. -/
theorem Network.bounded_normalized_error {G : Library} {m n : ℕ} (N : Network G m n)
    (B ε : ℝ) (hB : 0 ≤ B) (hε : 0 ≤ ε) (he : ε ≤ 1) (h : N.Bounded B ε) :
    ‖N.normalized-N.target‖ ≤ ε*(B+1)^N.length := by
  induction N with
  | nil n => simpa [Network.normalized_nil, Network.target, Network.length] using hε
  | cons s r ih =>
    rw [Network.normalized_cons]
    change ‖r.normalized.comp s.normalized-r.target.comp s.target‖ ≤ _
    have hn := r.bounded_normalized_norm B ε hB he h.2.2.2
    have hb := ih h.2.2.2
    calc
      _ ≤ ‖r.normalized‖*‖s.normalized-s.target‖ +
          ‖r.normalized-r.target‖*‖s.target‖ :=
        ExtractionError.composition_error _ _ _ _
      _ ≤ (B+1)^r.length*ε+(ε*(B+1)^r.length)*B :=
        add_le_add (mul_le_mul hn h.2.2.1 (norm_nonneg _) (by positivity))
          (mul_le_mul hb h.2.1 (norm_nonneg _) (by positivity))
      _ = ε*(B+1)^(Network.cons s r).length := by
        simp only [Network.length, pow_succ]
        ring

/-- Even an ideal bound exponential in q costs only (q+1) bits per stage.
Thus polynomial live width and number of stages give polynomial precision. -/
theorem Network.bounded_dyadic_error {G : Library} {m n : ℕ}
    (N : Network G m n) (q p : ℕ)
    (h : N.Bounded ((2:ℝ)^q) ((1/2:ℝ)^((q+1)*N.length+p))) :
    ‖N.normalized-N.target‖ ≤ (1/2:ℝ)^p := by
  have hε : (1/2:ℝ)^((q+1)*N.length+p) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  apply (N.bounded_normalized_error _ _ (by positivity) (by positivity) hε h).trans
  have hc : (2:ℝ)^q+1 ≤ (2:ℝ)^(q+1) := by
    have hq : (1:ℝ) ≤ 2^q := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith
  have hn := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2^q+1) hc N.length
  apply (mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ)≤(1/2)^((q+1)*N.length+p))).trans
  have hp : (1/2:ℝ)^((q+1)*N.length)*((2:ℝ)^(q+1))^N.length = 1 := by
    rw [pow_mul, ← mul_pow, ← mul_pow]
    norm_num
  rw [pow_add]
  nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤1/2) p]

theorem dyadic_lifting_budget (w d : ℕ) :
    (2:ℝ)^w*(1/2:ℝ)^(w+d) = (1/2:ℝ)^d := by
  rw [pow_add, ← mul_assoc, ← mul_pow]
  norm_num

end AmplitudeNorm.ResourceSimulationError
