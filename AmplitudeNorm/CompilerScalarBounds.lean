import AmplitudeNorm.PhysicalAtlasRealization
import Mathlib.Topology.Order.Compact

/-! Exponential bounds for the actual combined physical and projective scalar.
The positive lower bound is derived from compactness and denominator safety. -/
namespace AmplitudeNorm.CompilerScalarBounds
open ProjectiveWords ContractingWords

 theorem continuous_denominator {n : ℕ}
    (A : Matrix (Option (Fin n)) (Option (Fin n)) ℂ) :
    Continuous (fun z : EuclideanSpace ℂ (Fin n) => denominator A z.ofLp) := by
  simp only [denominator, Matrix.mulVec, dotProduct]
  apply continuous_finsetSum
  intro i hi
  cases i with
  | none => simp only [chart]; fun_prop
  | some i => simp only [chart]; fun_prop

 theorem uniform_multiplier_bounds {n t : ℕ}
    (A : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) ℂ)
    (μ : Fin t → ℂ) (hμ : ∀ i, μ i ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    (hden : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin n))‖ ≤ R →
      denominator (A i) z ≠ 0) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 ≤ hi ∧
      ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin n))‖ ≤ R →
        lo ≤ ‖μ i * denominator (A i) z‖ ∧ ‖μ i * denominator (A i) z‖ ≤ hi := by
  classical
  by_cases ht : Nonempty (Fin t)
  · let := ht
    let K : Set (Fin t × EuclideanSpace ℂ (Fin n)) := Set.univ ×ˢ Metric.closedBall 0 R
    have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall 0 R)
    have hne : K.Nonempty := ⟨(Classical.choice ht, 0), by simp [K, hR]⟩
    let f : Fin t × EuclideanSpace ℂ (Fin n) → ℝ := fun p => ‖μ p.1 * denominator (A p.1) p.2.ofLp‖
    have hf : Continuous f := by
      apply continuous_prod_of_discrete_left.mpr
      intro i
      exact (continuous_const (y := μ i) |>.mul (continuous_denominator (A i))).norm
    obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne hf.continuousOn
    have hxR : ‖x.2‖ ≤ R := by simpa [K] using hx.2
    have hn : 0 < f x := norm_pos_iff.mpr (mul_ne_zero (hμ x.1) (hden x.1 x.2.ofLp (by simpa using hxR)))
    refine ⟨f x, f y, hn, norm_nonneg _, ?_⟩
    intro i z hz
    have hp : (i, WithLp.toLp 2 z) ∈ K := by simpa [K] using hz
    exact ⟨hmin hp, hmax hp⟩
  · refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro i
    exact False.elim (ht ⟨i⟩)

theorem combined_scalar_eq {n t : ℕ}
    (A : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) ℂ)
    (μ : Fin t → ℂ) (w : List (Fin t)) (x : Fin n → ℂ) :
    (w.map μ).prod * scalarProduct (fun i => action (A i)) (fun i => denominator (A i)) w x =
      scalarProduct (fun i => action (A i)) (fun i z => μ i * denominator (A i) z) w x := by
  induction w with
  | nil => simp [scalarProduct]
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, scalarProduct]
    rw [← ih]
    ring

/-- The complete actual output scalar is exponentially bounded above and away
from zero. Constants depend only on the fixed alphabet and compact chart ball. -/
theorem physical_scalar_bounds {n t : ℕ}
    (A : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) ℂ)
    (μ : Fin t → ℂ) (hμ : ∀ i, μ i ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    (hden : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin n))‖ ≤ R →
      denominator (A i) z ≠ 0)
    (hinv : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin n))‖ ≤ R →
      ‖(WithLp.toLp 2 (action (A i) z) : EuclideanSpace ℂ (Fin n))‖ ≤ R) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 ≤ hi ∧ ∀ w : List (Fin t),
      lo ^ w.length ≤ ‖(w.map μ).prod * scalarProduct
        (fun i => action (A i)) (fun i => denominator (A i)) w 0‖ ∧
      ‖(w.map μ).prod * scalarProduct
        (fun i => action (A i)) (fun i => denominator (A i)) w 0‖ ≤ hi ^ w.length := by
  obtain ⟨lo, hi, hlo, hhi, hb⟩ := uniform_multiplier_bounds A μ hμ hR hden
  refine ⟨lo, hi, hlo, hhi, ?_⟩
  intro w
  rw [combined_scalar_eq]
  exact scalarProduct_bounds (B' := {z | ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin n))‖ ≤ R})
    hlo hhi hinv hb w (by simpa using hR)

/-- The exponential bounds give the paper's linear logarithmic-modulus bound. -/
theorem log_modulus_bound {s : ℂ} {lo hi : ℝ} {d : ℕ}
    (hlo : 0 < lo) (_hhi : 0 < hi)
    (hl : lo ^ d ≤ ‖s‖) (hu : ‖s‖ ≤ hi ^ d) :
    |Real.log ‖s‖| ≤ (|Real.log lo| + |Real.log hi|) * d := by
  have hs : 0 < ‖s‖ := lt_of_lt_of_le (pow_pos hlo d) hl
  have hl' := Real.log_le_log (pow_pos hlo d) hl
  have hu' := Real.log_le_log hs hu
  rw [Real.log_pow] at hl' hu'
  apply abs_le.mpr
  constructor
  · have ha := neg_abs_le (Real.log lo)
    have hb := abs_nonneg (Real.log hi)
    have hm := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    nlinarith
  · have ha := le_abs_self (Real.log hi)
    have hb := abs_nonneg (Real.log lo)
    have hm := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    nlinarith

theorem matrixWord_scaled {n t : ℕ}
    (A : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) ℂ)
    (μ : Fin t → ℂ) (w : List (Fin t)) :
    matrixWord (fun i => μ i • A i) w = (w.map μ).prod • matrixWord A w := by
  induction w with
  | nil => simp [matrixWord]
  | cons i w ih =>
    simp only [matrixWord, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      List.map_cons, List.prod_cons]
    rw [mul_comm]

/-- The complete variable physical scalar is exactly a fixed-matrix-word
entry, the expression consumed by the genuine FP raw-entry evaluator. -/
theorem physical_scalar_entry {n t : ℕ}
    (A : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) ℂ)
    (μ : Fin t → ℂ) {B' : Set (Fin n → ℂ)} (hzero : (0 : Fin n → ℂ) ∈ B')
    (hinv : ∀ i x, x ∈ B' → action (A i) x ∈ B')
    (hden : ∀ i x, x ∈ B' → denominator (A i) x ≠ 0) (w : List (Fin t)) :
    matrixWord (fun i => μ i • A i) w none none =
      (w.map μ).prod * scalarProduct (fun i => action (A i))
        (fun i => denominator (A i)) w 0 := by
  have he := congrFun (matrixWord_basis A hzero hinv hden w) none
  simp only [Matrix.mulVec_single_one, Pi.smul_apply, chart, smul_eq_mul, mul_one] at he
  change matrixWord A w none none = _ at he
  rw [matrixWord_scaled]
  change (w.map μ).prod * matrixWord A w none none = _
  rw [he]

end AmplitudeNorm.CompilerScalarBounds
