import AmplitudeNorm.DataFieldApproximation
import AmplitudeNorm.RationalPrecision
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Rational certificates for variable fixed-field distances

The interval endpoints use the actual fixed-field rational approximator and
rational arithmetic only. The data dependent error weights are computed from
the rational coordinates, not supplied by a real comparison oracle.
-/
namespace AmplitudeNorm.DataFieldDistanceIntervals
open DataFieldApproximation

noncomputable def realWeight (G : AlgebraicDataField) (x : G.fixedField) : ℚ :=
  ∑ i, |G.fieldCoordinates x i| *
    ((basisRealCertificate G i).upper - (basisRealCertificate G i).lower)
noncomputable def imagWeight (G : AlgebraicDataField) (x : G.fixedField) : ℚ :=
  ∑ i, |G.fieldCoordinates x i| *
    ((basisImagCertificate G i).upper - (basisImagCertificate G i).lower)

noncomputable def squaredApprox (G : AlgebraicDataField) (x : G.fixedField) (k : ℕ) : ℚ :=
  (approximateReal G x k)^2 + (approximateImag G x k)^2

noncomputable def squaredError (G : AlgebraicDataField) (x : G.fixedField) (k : ℕ) : ℚ :=
  let er := realWeight G x / (2 : ℚ)^k
  let ei := imagWeight G x / (2 : ℚ)^k
  er * (2 * |approximateReal G x k| + er) +
    ei * (2 * |approximateImag G x k| + ei)

theorem square_error {r a e : ℝ} (he : |r - a| ≤ e) :
    |r^2 - a^2| ≤ e * (2 * |r| + e) := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans he
  have ha : |a| ≤ |r| + e := by
    have h := abs_sub_le a r 0
    simp only [sub_zero, abs_sub_comm a r] at h
    linarith
  have hr : |r + a| ≤ 2 * |r| + e := (abs_add_le _ _).trans (by linarith)
  calc
    |r^2 - a^2| = |r - a| * |r + a| := by rw [← abs_mul]; congr 1; ring
    _ ≤ e * (2 * |r| + e) := mul_le_mul he hr (abs_nonneg _) he0

theorem squared_error (G : AlgebraicDataField) (x : G.fixedField) (k : ℕ) :
    |(squaredApprox G x k : ℝ) - ‖(x : ℂ)‖^2| ≤ (squaredError G x k : ℝ) := by
  have hr : |(approximateReal G x k : ℝ) - (x : ℂ).re| ≤
      ((realWeight G x / (2 : ℚ)^k : ℚ) : ℝ) := by
    simpa [realWeight] using approximateReal_error G x k
  have hi : |(approximateImag G x k : ℝ) - (x : ℂ).im| ≤
      ((imagWeight G x / (2 : ℚ)^k : ℚ) : ℝ) := by
    simpa [imagWeight] using approximateImag_error G x k
  have h₁ := square_error hr
  have h₂ := square_error hi
  have ht := abs_add_le
    ((approximateReal G x k : ℝ)^2 - (x : ℂ).re^2)
    ((approximateImag G x k : ℝ)^2 - (x : ℂ).im^2)
  have hn : ‖(x : ℂ)‖^2 = (x : ℂ).re^2 + (x : ℂ).im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hn]
  simp only [squaredApprox, squaredError, Rat.cast_add, Rat.cast_pow, Rat.cast_mul,
    Rat.cast_div, Rat.cast_ofNat, Rat.cast_abs] at *
  have heq : (approximateReal G x k : ℝ)^2 + (approximateImag G x k : ℝ)^2 -
      ((x : ℂ).re^2 + (x : ℂ).im^2) =
      ((approximateReal G x k : ℝ)^2 - (x : ℂ).re^2) +
      ((approximateImag G x k : ℝ)^2 - (x : ℂ).im^2) := by ring
  rw [heq]
  linarith

variable {ι : Type*} [Fintype ι]
noncomputable def distanceApprox (G : AlgebraicDataField) (x y : ι → G.fixedField) (k : ℕ) : ℚ :=
  ∑ i, squaredApprox G (x i - y i) k
noncomputable def distanceError (G : AlgebraicDataField) (x y : ι → G.fixedField) (k : ℕ) : ℚ :=
  ∑ i, squaredError G (x i - y i) k

/-- Rational endpoint tests certify squared Euclidean distances of variable
fixed-field states. No exact real-valued predicate occurs in the test. -/
theorem distance_interval (G : AlgebraicDataField) (x y : ι → G.fixedField) (k : ℕ) :
    let d := ‖(WithLp.toLp 2 (fun i => (x i : ℂ)) : EuclideanSpace ℂ ι) -
      WithLp.toLp 2 (fun i => (y i : ℂ))‖^2
    (distanceApprox G x y k - distanceError G x y k : ℚ) ≤ d ∧
      d ≤ (distanceApprox G x y k + distanceError G x y k : ℚ) := by
  have hs (i : ι) := abs_le.mp (squared_error G (x i - y i) k)
  have hl := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hs i).1)
  have hu := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hs i).2)
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hl hu
  dsimp only
  rw [EuclideanSpace.norm_sq_eq]
  simp only [distanceApprox, distanceError, Rat.cast_sub, Rat.cast_add, Rat.cast_sum]
  have heq : (∑ i, ‖((WithLp.toLp 2 (fun i => (x i : ℂ)) : EuclideanSpace ℂ ι) -
      WithLp.toLp 2 (fun i => (y i : ℂ))) i‖^2) = ∑ i, ‖((x i - y i : G.fixedField) : ℂ)‖^2 := by rfl
  rw [heq]
  constructor <;> linarith

/-- Finite rational-only scan. -/
def firstCertified {α : Type*} (letters : List α) (upper : α → ℚ) (threshold : ℚ) : Option α :=
  letters.find? (fun i => decide (upper i < threshold))

theorem firstCertified_sound {α : Type*} {letters : List α} {upper : α → ℚ}
    {threshold : ℚ} {i : α} (h : firstCertified letters upper threshold = some i) :
    i ∈ letters ∧ upper i < threshold := by
  have hh := List.find?_some (p := fun j => decide (upper j < threshold)) h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true hh⟩

/-- Certified upper bounds and strict slack force the rational scan to succeed. -/
theorem firstCertified_complete {α : Type*} (letters : List α) (upper : α → ℚ)
    (threshold : ℚ) (d : α → ℝ) (ε : ℝ)
    (hupper : ∀ i ∈ letters, (upper i : ℝ) ≤ d i + ε)
    (hslack : ∃ i ∈ letters, d i + ε < (threshold : ℝ)) :
    ∃ i, firstCertified letters upper threshold = some i := by
  obtain ⟨i, hi, hs⟩ := hslack
  have hut : upper i < threshold := by exact_mod_cast (hupper i hi).trans_lt hs
  have hn : firstCertified letters upper threshold ≠ none := by
    intro hn
    have hall := List.find?_eq_none.mp hn
    exact hall i hi (by simpa using hut)
  cases he : firstCertified letters upper threshold with
  | none => exact False.elim (hn he)
  | some j => exact ⟨j, rfl⟩

/-- Specialization to the actual variable-field squared-distance intervals. -/
theorem field_scan_sound {α : Type*} (G : AlgebraicDataField) (letters : List α)
    (centers : α → ι → G.fixedField) (x : ι → G.fixedField) (k : ℕ)
    (threshold : ℚ) {i : α}
    (h : firstCertified letters
      (fun j => distanceApprox G x (centers j) k + distanceError G x (centers j) k)
      threshold = some i) :
    ‖(WithLp.toLp 2 (fun j => (x j : ℂ)) : EuclideanSpace ℂ ι) -
      WithLp.toLp 2 (fun j => (centers i j : ℂ))‖^2 < (threshold : ℝ) := by
  have hs := (firstCertified_sound h).2
  exact (distance_interval G x (centers i) k).2.trans_lt (by exact_mod_cast hs)

noncomputable def realMagnitude (G : AlgebraicDataField) (x : G.fixedField) : ℚ :=
  ∑ i, |G.fieldCoordinates x i| *
    (|(basisRealCertificate G i).lower| + |(basisRealCertificate G i).upper|)
noncomputable def imagMagnitude (G : AlgebraicDataField) (x : G.fixedField) : ℚ :=
  ∑ i, |G.fieldCoordinates x i| *
    (|(basisImagCertificate G i).lower| + |(basisImagCertificate G i).upper|)

private theorem certificate_abs {a : ℝ}
    (c : FixedAlgebraicApproximation.RootCertificate a) (k : ℕ) :
    |(FixedAlgebraicApproximation.bisect c.polynomial c.lower c.upper k).1| ≤
      |c.lower| + |c.upper| := by
  have h := c.bisect_contains k
  have hl : c.lower ≤ (FixedAlgebraicApproximation.bisect c.polynomial c.lower c.upper k).1 := by
    exact_mod_cast h.1
  have hu : (FixedAlgebraicApproximation.bisect c.polynomial c.lower c.upper k).1 ≤ c.upper := by
    have := h.2.1.trans (h.2.2.1.trans h.2.2.2)
    exact_mod_cast this
  apply abs_le.mpr
  constructor <;> linarith [abs_nonneg c.lower, abs_nonneg c.upper,
    le_abs_self c.upper, neg_abs_le c.lower]

private theorem certificate_width {a : ℝ}
    (c : FixedAlgebraicApproximation.RootCertificate a) : 0 ≤ c.upper - c.lower := by
  have h : (c.lower : ℝ) < c.upper := c.lower_lt.trans c.lt_upper
  have hq : c.lower < c.upper := by exact_mod_cast h
  linarith

theorem approximateReal_magnitude (G : AlgebraicDataField) (x : G.fixedField) (k : ℕ) :
    |approximateReal G x k| ≤ realMagnitude G x := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (certificate_abs (basisRealCertificate G i) k) (abs_nonneg _)

theorem approximateImag_magnitude (G : AlgebraicDataField) (x : G.fixedField) (k : ℕ) :
    |approximateImag G x k| ≤ imagMagnitude G x := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (certificate_abs (basisImagCertificate G i) k) (abs_nonneg _)

noncomputable def squaredBudget (G : AlgebraicDataField) (x : G.fixedField) : ℚ :=
  realWeight G x * (2 * realMagnitude G x + realWeight G x) +
    imagWeight G x * (2 * imagMagnitude G x + imagWeight G x)

theorem squaredError_budget (G : AlgebraicDataField) (x : G.fixedField) (k : ℕ) :
    squaredError G x k ≤ squaredBudget G x / (2 : ℚ)^k := by
  have hr : 0 ≤ realWeight G x := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (abs_nonneg _) (certificate_width (basisRealCertificate G i))
  have hi : 0 ≤ imagWeight G x := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (abs_nonneg _) (certificate_width (basisImagCertificate G i))
  have h₁ := RationalPrecision.square_budget (k := k) hr (approximateReal_magnitude G x k)
  have h₂ := RationalPrecision.square_budget (k := k) hi (approximateImag_magnitude G x k)
  simpa [squaredError, squaredBudget, add_div] using add_le_add h₁ h₂

noncomputable def distanceBudget (G : AlgebraicDataField) (x y : ι → G.fixedField) : ℚ :=
  ∑ i, squaredBudget G (x i - y i)

theorem distanceError_budget (G : AlgebraicDataField) (x y : ι → G.fixedField) (k : ℕ) :
    distanceError G x y k ≤ distanceBudget G x y / (2 : ℚ)^k := by
  rw [distanceBudget, Finset.sum_div]
  exact Finset.sum_le_sum (fun i _ => squaredError_budget G (x i - y i) k)

/-- State-dependent precision determined using rational arithmetic only. -/
noncomputable def certifiedUpper (G : AlgebraicDataField) (x y : ι → G.fixedField)
    (δ : ℚ) (hδ : 0 < δ) : ℚ :=
  let k := RationalPrecision.precision (2 * distanceBudget G x y) δ hδ
  distanceApprox G x y k + distanceError G x y k

theorem certifiedUpper_bounds (G : AlgebraicDataField) (x y : ι → G.fixedField)
    (δ : ℚ) (hδ : 0 < δ) :
    let d := ‖(WithLp.toLp 2 (fun i => (x i : ℂ)) : EuclideanSpace ℂ ι) -
      WithLp.toLp 2 (fun i => (y i : ℂ))‖^2
    d ≤ (certifiedUpper G x y δ hδ : ℝ) ∧
      (certifiedUpper G x y δ hδ : ℝ) < d + (δ : ℝ) := by
  let k := RationalPrecision.precision (2 * distanceBudget G x y) δ hδ
  have hinterval := distance_interval G x y k
  have hbudget := distanceError_budget G x y k
  have hprecision := RationalPrecision.precision_correct (2 * distanceBudget G x y) δ hδ
  have he : 2 * distanceError G x y k < δ := by
    change (2 * distanceBudget G x y) / (2 : ℚ)^k < δ at hprecision
    nlinarith [show (2 * distanceBudget G x y) / (2 : ℚ)^k =
      2 * (distanceBudget G x y / (2 : ℚ)^k) by ring]
  have her : 2 * (distanceError G x y k : ℝ) < (δ : ℝ) := by exact_mod_cast he
  dsimp only at hinterval ⊢
  change _ ≤ ((distanceApprox G x y k + distanceError G x y k : ℚ) : ℝ) ∧
    ((distanceApprox G x y k + distanceError G x y k : ℚ) : ℝ) < _
  refine ⟨hinterval.2, ?_⟩
  push_cast at hinterval ⊢
  linarith [hinterval.1]

/-- The runtime selector evaluates certified rational upper endpoints and
scans the fixed finite alphabet. -/
noncomputable def selectCenter {t : ℕ} (G : AlgebraicDataField)
    (centers : Fin t → ι → G.fixedField) (x : ι → G.fixedField)
    (threshold δ : ℚ) (hδ : 0 < δ) : Option (Fin t) :=
  firstCertified (List.finRange t) (fun i => certifiedUpper G x (centers i) δ hδ) threshold

theorem selectCenter_success {t : ℕ} (G : AlgebraicDataField)
    (centers : Fin t → ι → G.fixedField) (x : ι → G.fixedField)
    (threshold δ : ℚ) (hδ : 0 < δ)
    (hnet : ∃ i, ‖(WithLp.toLp 2 (fun j => (x j : ℂ)) : EuclideanSpace ℂ ι) -
      WithLp.toLp 2 (fun j => (centers i j : ℂ))‖^2 + (δ : ℝ) < (threshold : ℝ)) :
    ∃ i, selectCenter G centers x threshold δ hδ = some i ∧
      ‖(WithLp.toLp 2 (fun j => (x j : ℂ)) : EuclideanSpace ℂ ι) -
        WithLp.toLp 2 (fun j => (centers i j : ℂ))‖^2 < (threshold : ℝ) := by
  obtain ⟨i, hi⟩ := firstCertified_complete (List.finRange t)
    (fun i => certifiedUpper G x (centers i) δ hδ) threshold
    (fun i => ‖(WithLp.toLp 2 (fun j => (x j : ℂ)) : EuclideanSpace ℂ ι) -
      WithLp.toLp 2 (fun j => (centers i j : ℂ))‖^2) δ
    (fun i _ => (certifiedUpper_bounds G x (centers i) δ hδ).2.le)
    (by obtain ⟨i, hi⟩ := hnet; exact ⟨i, by simp, hi⟩)
  refine ⟨i, hi, ?_⟩
  have hs := (firstCertified_sound hi).2
  exact (certifiedUpper_bounds G x (centers i) δ hδ).1.trans_lt (by exact_mod_cast hs)

/-- The strict 3R/64 actual-center net guarantees success at threshold R/16,
with the explicit rational error margin R²/1024. -/
theorem selectCenter_geometric {t : ℕ} (G : AlgebraicDataField)
    (centers : Fin t → ι → G.fixedField) (x : ι → G.fixedField)
    (R : ℚ) (hR : 0 < R)
    (hnet : ∃ i, ‖(WithLp.toLp 2 (fun j => (x j : ℂ)) : EuclideanSpace ℂ ι) -
      WithLp.toLp 2 (fun j => (centers i j : ℂ))‖ < 3 * (R : ℝ) / 64) :
    ∃ i, selectCenter G centers x ((R / 16)^2) (R^2 / 1024) (by positivity) = some i ∧
      ‖(WithLp.toLp 2 (fun j => (x j : ℂ)) : EuclideanSpace ℂ ι) -
        WithLp.toLp 2 (fun j => (centers i j : ℂ))‖ ≤ (R : ℝ) / 16 := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hs : ∃ i, ‖(WithLp.toLp 2 (fun j => (x j : ℂ)) : EuclideanSpace ℂ ι) -
      WithLp.toLp 2 (fun j => (centers i j : ℂ))‖^2 +
      ((R^2 / 1024 : ℚ) : ℝ) < (((R / 16)^2 : ℚ) : ℝ) := by
    obtain ⟨i, hi⟩ := hnet
    refine ⟨i, ?_⟩
    push_cast
    have hn := norm_nonneg ((WithLp.toLp 2 (fun j => (x j : ℂ)) : EuclideanSpace ℂ ι) -
      WithLp.toLp 2 (fun j => (centers i j : ℂ)))
    nlinarith [sq_nonneg ((R : ℝ))]
  obtain ⟨i, hi, he⟩ := selectCenter_success G centers x ((R / 16)^2) (R^2 / 1024)
    (by positivity) hs
  refine ⟨i, hi, ?_⟩
  push_cast at he
  nlinarith [norm_nonneg ((WithLp.toLp 2 (fun j => (x j : ℂ)) : EuclideanSpace ℂ ι) -
    WithLp.toLp 2 (fun j => (centers i j : ℂ)))]

end AmplitudeNorm.DataFieldDistanceIntervals
