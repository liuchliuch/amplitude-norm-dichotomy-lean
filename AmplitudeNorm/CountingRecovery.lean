import AmplitudeNorm.CountingArithmetic

namespace AmplitudeNorm.CountingRecovery

abbrev Interval := ℤ × ℤ

def shift (I : Interval) : ℤ := I.1 - (I.2 - I.1)
def lower (I : Interval) (r : ℚ) : ℚ := (shift I : ℚ) + r / (17 / 16) - 1 / 64
def upper (I : Interval) (r : ℚ) : ℚ := (shift I : ℚ) + (17 / 16) * r + 1 / 64

def update (I : Interval) (r : ℚ) : Interval :=
  (max I.1 ⌈lower I r⌉, min I.2 ⌊upper I r⌋)

/-- The algorithm only passes its endpoints to the estimate procedure. The true
count is not an argument to this procedure or to the update algorithm. -/
def step (estimate : Interval → ℚ) (I : Interval) : Interval :=
  if I.1 < I.2 then update I (estimate I) else I

def recover (estimate : Interval → ℚ) : ℕ → Interval → Interval
  | 0, I => I
  | t + 1, I => recover estimate t (step estimate I)

def Contains (N B : ℤ) (I : Interval) : Prop :=
  0 ≤ I.1 ∧ I.1 ≤ N ∧ N ≤ I.2 ∧ I.2 ≤ B

/-- Numerical specification of the independent estimate procedure, relative to
the mathematical target being analyzed. It makes no machine-time assertion. -/
def EstimateLaw (N B : ℤ) (estimate : Interval → ℚ) : Prop :=
  ∀ I, Contains N B I → I.1 < I.2 → ∃ z : ℚ,
    |z - ((N - shift I : ℤ) : ℚ)| ≤ 1 / 64 ∧
    estimate I / (17 / 16) ≤ z ∧ z ≤ (17 / 16) * estimate I

theorem update_correct (N B : ℤ) (I : Interval) (r z : ℚ)
    (h : Contains N B I) (hne : I.1 < I.2)
    (he : |z - ((N - shift I : ℤ) : ℚ)| ≤ 1 / 64)
    (hl : r / (17 / 16) ≤ z) (hu : z ≤ (17 / 16) * r) :
    Contains N B (update I r) ∧
      2 * ((update I r).2 - (update I r).1) < I.2 - I.1 := by
  obtain ⟨h0, hLN, hNU, hB⟩ := h
  have hlo : lower I r ≤ (N : ℚ) := by
    obtain ⟨he1, he2⟩ := abs_le.mp he
    simp only [Int.cast_sub] at he1 he2
    dsimp [lower]
    linarith
  have hhi : (N : ℚ) ≤ upper I r := by
    obtain ⟨he1, he2⟩ := abs_le.mp he
    simp only [Int.cast_sub] at he1 he2
    dsimp [upper]
    linarith
  have hcontain : Contains N B (update I r) := by
    refine ⟨h0.trans (le_max_left _ _), max_le hLN (Int.ceil_le.mpr hlo),
      le_min hNU (Int.le_floor.mpr hhi), (min_le_left _ _).trans hB⟩
  refine ⟨hcontain, ?_⟩
  have hq : ((N - shift I : ℤ) : ℚ) ≤ 2 * ((I.2 - I.1 : ℤ) : ℚ) := by
    exact_mod_cast (show N - shift I ≤ 2 * (I.2 - I.1) by dsimp [shift]; omega)
  have hw : (1 : ℚ) ≤ ((I.2 - I.1 : ℤ) : ℚ) := by exact_mod_cast (show 1 ≤ I.2 - I.1 by omega)
  have he2 := (abs_le.mp he).2
  have hwidth : upper I r - lower I r < ((I.2 - I.1 : ℤ) : ℚ) / 2 := by
    dsimp [lower, upper]
    push_cast at hq hw he2
    norm_num at hl ⊢
    linarith
  have hf : (((update I r).2 : ℤ) : ℚ) ≤ upper I r :=
    (Int.cast_le.mpr (min_le_right _ _)).trans (Int.floor_le _)
  have hc : lower I r ≤ (((update I r).1 : ℤ) : ℚ) :=
    (Int.le_ceil _).trans (Int.cast_le.mpr (le_max_right _ _))
  have : (2 : ℚ) * (((update I r).2 : ℚ) - ((update I r).1 : ℚ)) <
      (I.2 : ℚ) - (I.1 : ℚ) := by push_cast at hwidth; linarith
  exact_mod_cast this

theorem step_correct {N B : ℤ} {estimate : Interval → ℚ}
    (law : EstimateLaw N B estimate) (I : Interval) (h : Contains N B I) :
    Contains N B (step estimate I) ∧
      (I.1 < I.2 → 2 * ((step estimate I).2 - (step estimate I).1) < I.2 - I.1) := by
  by_cases hn : I.1 < I.2
  · obtain ⟨z, he, hl, hu⟩ := law I h hn
    simpa [step, hn] using update_correct N B I (estimate I) z h hn he hl hu
  · simp [step, hn, h]

/-- Every actual query shift is in the permitted range and has a positive gap. -/
theorem query_safe {N B : ℤ} {I : Interval} (h : Contains N B I) (hn : I.1 < I.2) :
    -B ≤ shift I ∧ shift I ≤ B ∧ 1 ≤ N - shift I := by
  obtain ⟨h0, hl, hu, hB⟩ := h
  dsimp [shift]
  omega

/-- The normalized intermediate quantity is bounded away from zero at every
nontrivial interval; no accuracy promise at zero is used. -/
theorem estimate_nonzero {N B : ℤ} {I : Interval} {z : ℚ}
    (h : Contains N B I) (hn : I.1 < I.2)
    (he : |z - ((N - shift I : ℤ) : ℚ)| ≤ 1 / 64) :
    63 / 64 ≤ z ∧ z ≠ 0 := by
  have hq : (1 : ℚ) ≤ ((N - shift I : ℤ) : ℚ) := by
    exact_mod_cast (query_safe h hn).2.2
  have hh := (abs_le.mp he).1
  constructor
  · linarith
  · intro hz; linarith

/-- Integer width halves, with a stronger strict inequality proved above. -/
theorem step_width_halves {N B : ℤ} {estimate : Interval → ℚ}
    (law : EstimateLaw N B estimate) (I : Interval) (h : Contains N B I) :
    (step estimate I).2 - (step estimate I).1 ≤ (I.2 - I.1) / 2 := by
  by_cases hn : I.1 < I.2
  · have := (step_correct law I h).2 hn
    omega
  · have heq : I.2 - I.1 = 0 := by obtain ⟨_, hl, hu, _⟩ := h; omega
    simp [step, hn, heq]

theorem recover_contains {N B : ℤ} {estimate : Interval → ℚ}
    (law : EstimateLaw N B estimate) (t : ℕ) (I : Interval) (h : Contains N B I) :
    Contains N B (recover estimate t I) := by
  induction t generalizing I with
  | zero => exact h
  | succ t ih => exact ih _ (step_correct law I h).1

/-- A width strictly below 2^t becomes a singleton in t updates. -/
theorem recover_singleton {N B : ℤ} {estimate : Interval → ℚ}
    (law : EstimateLaw N B estimate) (t : ℕ) (I : Interval)
    (h : Contains N B I) (hw : I.2 - I.1 < (2 : ℤ) ^ t) :
    recover estimate t I = (N, N) := by
  induction t generalizing I with
  | zero =>
    simp only [pow_zero] at hw
    obtain ⟨h0, hl, hu, hB⟩ := h
    have ha : I.1 = N := by omega
    have hb : I.2 = N := by omega
    exact Prod.ext ha hb
  | succ t ih =>
    apply ih (step estimate I) (step_correct law I h).1
    by_cases hn : I.1 < I.2
    · have hc := (step_correct law I h).2 hn
      rw [pow_succ] at hw
      omega
    · have heq : I.2 - I.1 = 0 := by obtain ⟨_, hl, hu, _⟩ := h; omega
      simp only [step, if_neg hn, heq]
      positivity

theorem recover_count (n : ℕ) (N : ℤ) (estimate : Interval → ℚ)
    (h0 : 0 ≤ N) (hN : N ≤ (2 : ℤ) ^ n)
    (law : EstimateLaw N (2 ^ n) estimate) :
    recover estimate (n + 1) (0, 2 ^ n) = (N, N) := by
  apply recover_singleton law
  · exact ⟨le_refl _, h0, hN, le_refl _⟩
  · simp only [sub_zero, pow_succ]
    have : (0 : ℤ) < 2 ^ n := by positivity
    omega

end AmplitudeNorm.CountingRecovery
