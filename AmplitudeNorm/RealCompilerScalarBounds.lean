import AmplitudeNorm.CompilerScalarBounds
import AmplitudeNorm.RealProjectiveWords

/-! Scalar control on the real invariant ball, embedded in the complex physical
space. No denominator or cover hypothesis on a complex ball is used. -/
namespace AmplitudeNorm.RealCompilerScalarBounds
open ProjectiveWords ContractingWords RealProjectiveWords

theorem continuous_denominator {n : ℕ}
    (A : Matrix (Option (Fin n)) (Option (Fin n)) ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin n) => denominator A z.ofLp) := by
  simp only [denominator, Matrix.mulVec, dotProduct]
  apply continuous_finsetSum
  intro i hi
  cases i with
  | none => simp only [chart]; fun_prop
  | some i => simp only [chart]; fun_prop

theorem uniform_multiplier_bounds {n t : ℕ}
    (A : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) ℝ)
    (μ : Fin t → ℂ) (hμ : ∀ i, μ i ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    (hden : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))‖ ≤ R →
      denominator (A i) z ≠ 0) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧
      ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))‖ ≤ R →
        lo ≤ ‖μ i * ((denominator (A i) z : ℝ) : ℂ)‖ ∧
          ‖μ i * ((denominator (A i) z : ℝ) : ℂ)‖ ≤ hi := by
  classical
  by_cases ht : Nonempty (Fin t)
  · let := ht
    let K : Set (Fin t × EuclideanSpace ℝ (Fin n)) := Set.univ ×ˢ Metric.closedBall 0 R
    have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall 0 R)
    have hne : K.Nonempty := ⟨(Classical.choice ht, 0), by simp [K, hR]⟩
    let f : Fin t × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun p => ‖μ p.1 * ((denominator (A p.1) p.2.ofLp : ℝ) : ℂ)‖
    have hf : Continuous f := by
      apply continuous_prod_of_discrete_left.mpr
      intro i
      exact (continuous_const (y := μ i) |>.mul
        (Complex.continuous_ofReal.comp (continuous_denominator (A i)))).norm
    obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne hf.continuousOn
    have hpos : ∀ p ∈ K, 0 < f p := by
      intro p hp
      have hpR : ‖p.2‖ ≤ R := by simpa [K] using hp.2
      apply norm_pos_iff.mpr
      apply mul_ne_zero (hμ p.1)
      exact_mod_cast hden p.1 p.2.ofLp (by simpa using hpR)
    refine ⟨f x, f y, hpos x hx, hpos y hy, ?_⟩
    intro i z hz
    have hp : (i, WithLp.toLp 2 z) ∈ K := by simpa [K] using hz
    exact ⟨hmin hp, hmax hp⟩
  · refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro i
    exact False.elim (ht ⟨i⟩)

theorem physical_scalar_bounds {n t : ℕ}
    (A : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) ℝ)
    (μ : Fin t → ℂ) (hμ : ∀ i, μ i ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    (hden : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))‖ ≤ R →
      denominator (A i) z ≠ 0)
    (hinv : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))‖ ≤ R →
      ‖(WithLp.toLp 2 (action (A i) z) : EuclideanSpace ℝ (Fin n))‖ ≤ R) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ w : List (Fin t),
      lo ^ w.length ≤ ‖(w.map μ).prod * scalarProduct
        (fun i => action ((A i).map Complex.ofReal))
        (fun i => denominator ((A i).map Complex.ofReal)) w 0‖ ∧
      ‖(w.map μ).prod * scalarProduct
        (fun i => action ((A i).map Complex.ofReal))
        (fun i => denominator ((A i).map Complex.ofReal)) w 0‖ ≤ hi ^ w.length := by
  obtain ⟨lo, hi, hlo, hhi, hb⟩ := uniform_multiplier_bounds A μ hμ hR hden
  let B : Set (Fin n → ℝ) := {z | ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))‖ ≤ R}
  have hzero : (0 : Fin n → ℂ) ∈ liftVec '' B := ⟨0, by simpa [B] using hR, rfl⟩
  have hiC := lifted_invariance A (B := B) hinv
  have hbC : ∀ i z, z ∈ liftVec '' B →
      lo ≤ ‖μ i * denominator ((A i).map Complex.ofReal) z‖ ∧
        ‖μ i * denominator ((A i).map Complex.ofReal) z‖ ≤ hi := by
    rintro i _ ⟨z, hz, rfl⟩
    rw [denominator_lift]
    exact hb i z hz
  refine ⟨lo, hi, hlo, hhi, ?_⟩
  intro w
  rw [CompilerScalarBounds.combined_scalar_eq]
  exact scalarProduct_bounds hlo hhi.le hiC hbC w hzero

theorem scaled_log_modulus_bound {c s : ℂ} (hc : c ≠ 0)
    {lo hi : ℝ} {d : ℕ} (hlo : 0 < lo) (hhi : 0 < hi)
    (hl : lo ^ d ≤ ‖s‖) (hu : ‖s‖ ≤ hi ^ d) :
    |Real.log ‖c*s‖| ≤
      (|Real.log ‖c‖| + |Real.log lo| + |Real.log hi|) * (d+1) := by
  have hs : 0 < ‖s‖ := lt_of_lt_of_le (pow_pos hlo d) hl
  have hb := CompilerScalarBounds.log_modulus_bound hlo hhi hl hu
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hc) hs.ne']
  have ha := abs_add_le (Real.log ‖c‖) (Real.log ‖s‖)
  have hc0 := abs_nonneg (Real.log ‖c‖)
  have hl0 := abs_nonneg (Real.log lo)
  have hh0 := abs_nonneg (Real.log hi)
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

theorem physical_scaled_log_bound {n t : ℕ}
    (A : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) ℝ)
    (μ : Fin t → ℂ) (hμ : ∀ i, μ i ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    (hden : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))‖ ≤ R →
      denominator (A i) z ≠ 0)
    (hinv : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))‖ ≤ R →
      ‖(WithLp.toLp 2 (action (A i) z) : EuclideanSpace ℝ (Fin n))‖ ≤ R)
    (c : ℂ) (hc : c ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List (Fin t),
      |Real.log ‖c * ((w.map μ).prod * scalarProduct
        (fun i => action ((A i).map Complex.ofReal))
        (fun i => denominator ((A i).map Complex.ofReal)) w 0)‖| ≤ C*(w.length+1) := by
  obtain ⟨lo, hi, hlo, hhi, hb⟩ := physical_scalar_bounds A μ hμ hR hden hinv
  refine ⟨|Real.log ‖c‖| + |Real.log lo| + |Real.log hi|, by positivity, ?_⟩
  intro w
  exact scaled_log_modulus_bound hc hlo hhi (hb w).1 (hb w).2

end AmplitudeNorm.RealCompilerScalarBounds
