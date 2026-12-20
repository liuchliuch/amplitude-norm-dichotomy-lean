import AmplitudeNorm.DataFieldRelativeModulus
import AmplitudeNorm.ProjectiveWords
import PlanarHom.FixedVectorMachines
import PlanarHom.ConditionalMachines

/-! Genuine TM2 polynomial-time primitives for one backward compiler step.
A fixed relative precision suffices for center testing; no unbounded precision
search or exact real comparison is executed. The alphabet and radius are fixed. -/
noncomputable section
namespace AmplitudeNorm.ContractingStepMachine
open PlanarHom Complexity ArithmeticCircuitPrimitives RationalCircuits BinaryArithmetic
open scoped BigOperators
variable (F : AlgebraicDataField) {n : ℕ}
abbrev State := Fin n → F.fixedField
abbrev stateEncoding := F.fieldEncoding.vector n

def upperDistance (c x : State F (n := n)) : ℚ :=
  (256 / 225 : ℚ) * ∑ j, (F.relativeModulusAlgorithm.approximate (x j - c j) 4)^2

theorem fp_upperDistance (c : State F (n := n)) :
    FP (stateEncoding F) BitEncoding.rat (upperDistance F c) := by
  have hmod (j : Fin n) : FP (stateEncoding F) BitEncoding.rat
      (fun x => F.relativeModulusAlgorithm.approximate (x j - c j) 4) := by
    have hx := FixedVectorMachines.fp_coordinate F.fieldEncoding n j
    have hd := (hx.pair (fp_const (stateEncoding F) F.fieldEncoding (-c j))).comp F.fp_field_addition
    have hp := hd.pair (fp_const (stateEncoding F) BitEncoding.unaryNat 4)
    exact (hp.comp F.relativeModulus_fp).congr (fun x => by simp [sub_eq_add_neg])
  have hs : FP (stateEncoding F) BitEncoding.rat
      (fun x => ∑ j, (F.relativeModulusAlgorithm.approximate (x j - c j) 4)^2) := by
    apply FiniteRationalCircuits.fp_sum
    intro j
    exact ((hmod j).pair (hmod j) |>.comp fp_rational_multiplication).congr (fun x => by simp [pow_two])
  exact ((fp_const (stateEncoding F) BitEncoding.rat (256 / 225)).pair hs).comp fp_rational_multiplication

theorem fp_centerTest (c : State F (n := n)) (threshold : ℚ) :
    FP (stateEncoding F) BitEncoding.bool (fun x => decide (upperDistance F c x ≤ threshold)) := by
  have h := ((fp_upperDistance F c).pair (fp_const (stateEncoding F) BitEncoding.rat threshold)).comp
    fp_rational_subtraction
  exact (h.comp AlgebraicBisectionMachine.fp_rat_nonpositive).congr
    (fun x => by simp only [Function.comp_def, sub_nonpos])

private theorem fp_field_sum {α β : Type} (ea : BitEncoding α) (s : Finset β)
    (f : α → β → F.fixedField) (hf : ∀ i, FP ea F.fieldEncoding (fun x => f x i)) :
    FP ea F.fieldEncoding (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fp_const ea F.fieldEncoding 0
  | @insert i s hi ih =>
    exact (((hf i).pair ih).comp F.fp_field_addition).congr (fun x => by simp [hi])

/-- Actual field-coordinate matrix row evaluation is FP. -/
theorem fp_row (M : Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField)
    (i : Option (Fin n)) :
    FP (stateEncoding F) F.fieldEncoding
      (fun x : State F => M i none + ∑ j, M i (some j) * x j) := by
  have hs : FP (stateEncoding F) F.fieldEncoding (fun x : State F => ∑ j, M i (some j) * x j) := by
    apply fp_field_sum
    intro j
    exact ((fp_const (stateEncoding F) F.fieldEncoding (M i (some j))).pair
      (FixedVectorMachines.fp_coordinate F.fieldEncoding n j)).comp F.fp_field_multiplication
  exact ((fp_const (stateEncoding F) F.fieldEncoding (M i none)).pair hs).comp F.fp_field_addition

/-- Fixed inverse matrices are hardwired; each actual update divides the
computed tail coordinates by the computed first coordinate. -/
theorem fp_projectiveUpdate (M : Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField) :
    FP (stateEncoding F) (stateEncoding F) (ProjectiveWords.action M) := by
  apply FixedVectorMachines.fp_assemble
  intro i
  exact (((fp_row F M (some i)).pair (fp_row F M none)).comp F.fp_field_division).congr
    (fun x => by simp [ProjectiveWords.action, ProjectiveWords.denominator, ProjectiveWords.chart,
      Matrix.mulVec, dotProduct, Fintype.sum_option])

/-- A fixed finite scan chooses and executes an actual inverse matrix update.
The default is never reached on the certified geometric domain. -/
def step {t : ℕ} (centers : Fin t → State F (n := n))
    (inverse : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField)
    (threshold : ℚ) (fallback : Fin t) : List (Fin t) → State F (n := n) → ℕ × State F (n := n)
  | [], x => (fallback.val, ProjectiveWords.action (inverse fallback) x)
  | i :: rest, x => if upperDistance F (centers i) x ≤ threshold
      then (i.val, ProjectiveWords.action (inverse i) x)
      else step centers inverse threshold fallback rest x

/-- A real finite TM2 machine, assembled from arithmetic, pair, vector and
conditional machines. No FP assumption on the step is introduced. -/
theorem fp_step {t : ℕ} (centers : Fin t → State F (n := n))
    (inverse : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField)
    (threshold : ℚ) (fallback : Fin t) (letters : List (Fin t)) :
    FP (stateEncoding F) (BitEncoding.nat.prod (stateEncoding F))
      (step F centers inverse threshold fallback letters) := by
  induction letters with
  | nil => exact (fp_const (stateEncoding F) BitEncoding.nat fallback.val).pair (fp_projectiveUpdate F _)
  | cons i rest ih =>
    exact FP.ite (fp_centerTest F (centers i) threshold)
      ((fp_const (stateEncoding F) BitEncoding.nat i.val).pair (fp_projectiveUpdate F _)) ih

theorem coordinate_upper_bounds (x : F.fixedField) :
    ‖(x : ℂ)‖^2 ≤ (256 / 225 : ℝ) * (F.relativeModulusAlgorithm.approximate x 4 : ℝ)^2 ∧
      (256 / 225 : ℝ) * (F.relativeModulusAlgorithm.approximate x 4 : ℝ)^2 ≤
        (289 / 225 : ℝ) * ‖(x : ℂ)‖^2 := by
  have hr := F.relativeModulus_relative_error x 4
  norm_num at hr
  obtain ⟨hl, hu⟩ := abs_le.mp hr
  have hn := F.relativeModulus_nonnegative x 4
  have hnr : (0 : ℝ) ≤ F.relativeModulusAlgorithm.approximate x 4 := by exact_mod_cast hn
  have hx := norm_nonneg (x : ℂ)
  constructor <;> nlinarith

theorem upperDistance_bounds (c x : State F (n := n)) :
    let d := ‖(WithLp.toLp 2 (fun j => (x j : ℂ)) : EuclideanSpace ℂ (Fin n)) -
      WithLp.toLp 2 (fun j => (c j : ℂ))‖^2
    d ≤ (upperDistance F c x : ℝ) ∧ (upperDistance F c x : ℝ) ≤ (289 / 225 : ℝ) * d := by
  have hl := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
    (coordinate_upper_bounds F (x j - c j)).1)
  have hu := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) =>
    (coordinate_upper_bounds F (x j - c j)).2)
  dsimp only
  rw [EuclideanSpace.norm_sq_eq]
  simp only [upperDistance, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_sum,
    Rat.cast_pow, Finset.mul_sum]
  exact ⟨hl, hu⟩

/-- Fixed relative precision four is enough for the strict atlas margin. -/
theorem upperDistance_accepts (c x : State F (n := n)) (R : ℚ) (hR : 0 < R)
    (hclose : ‖(WithLp.toLp 2 (fun j => (x j : ℂ)) : EuclideanSpace ℂ (Fin n)) -
      WithLp.toLp 2 (fun j => (c j : ℂ))‖ < 3 * (R : ℝ) / 64) :
    upperDistance F c x ≤ (R / 16)^2 := by
  have hbound := (upperDistance_bounds F c x).2
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hn := norm_nonneg ((WithLp.toLp 2 (fun j => (x j : ℂ)) : EuclideanSpace ℂ (Fin n)) -
    WithLp.toLp 2 (fun j => (c j : ℂ)))
  have h : (upperDistance F c x : ℝ) ≤ ((R : ℝ) / 16)^2 := by
    dsimp only at hbound
    nlinarith
  exact_mod_cast h

theorem upperDistance_sound (c x : State F (n := n)) (R : ℚ) (hR : 0 < R)
    (haccept : upperDistance F c x ≤ (R / 16)^2) :
    ‖(WithLp.toLp 2 (fun j => (x j : ℂ)) : EuclideanSpace ℂ (Fin n)) -
      WithLp.toLp 2 (fun j => (c j : ℂ))‖ ≤ (R : ℝ) / 16 := by
  have hbound := (upperDistance_bounds F c x).1
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have h : (upperDistance F c x : ℝ) ≤ ((R : ℝ) / 16)^2 := by exact_mod_cast haccept
  dsimp only at hbound
  nlinarith [norm_nonneg ((WithLp.toLp 2 (fun j => (x j : ℂ)) : EuclideanSpace ℂ (Fin n)) -
    WithLp.toLp 2 (fun j => (c j : ℂ)))]

/-- Successful finite scanning returns an original alphabet index and applies
exactly its specified inverse matrix. -/
theorem step_selected {t : ℕ} (centers : Fin t → State F (n := n))
    (inverse : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField)
    (threshold : ℚ) (fallback : Fin t) (letters : List (Fin t)) (x : State F)
    (hw : ∃ i ∈ letters, upperDistance F (centers i) x ≤ threshold) :
    ∃ i ∈ letters, upperDistance F (centers i) x ≤ threshold ∧
      step F centers inverse threshold fallback letters x =
        (i.val, ProjectiveWords.action (inverse i) x) := by
  induction letters with
  | nil => simp at hw
  | cons i rest ih =>
    by_cases hi : upperDistance F (centers i) x ≤ threshold
    · exact ⟨i, by simp, hi, by simp [step, hi]⟩
    · obtain ⟨j, hj, htest⟩ := hw
      have hj' : j ∈ rest := by
        rcases List.mem_cons.mp hj with he | he
        · subst j; exact False.elim (hi htest)
        · exact he
      obtain ⟨a, ha, ht, he⟩ := ih ⟨j, hj', htest⟩
      exact ⟨a, by simp [ha], ht, by simpa [step, hi] using he⟩

theorem step_geometric {t : ℕ} (centers : Fin t → State F (n := n))
    (inverse : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField)
    (fallback : Fin t) (x : State F) (R : ℚ) (hR : 0 < R)
    (hnet : ∃ i, ‖(WithLp.toLp 2 (fun j => (x j : ℂ)) : EuclideanSpace ℂ (Fin n)) -
      WithLp.toLp 2 (fun j => (centers i j : ℂ))‖ < 3 * (R : ℝ) / 64) :
    ∃ i, step F centers inverse ((R / 16)^2) fallback (List.finRange t) x =
        (i.val, ProjectiveWords.action (inverse i) x) ∧
      ‖(WithLp.toLp 2 (fun j => (x j : ℂ)) : EuclideanSpace ℂ (Fin n)) -
        WithLp.toLp 2 (fun j => (centers i j : ℂ))‖ ≤ (R : ℝ) / 16 := by
  have hw : ∃ i ∈ List.finRange t, upperDistance F (centers i) x ≤ (R / 16)^2 := by
    obtain ⟨i, hi⟩ := hnet
    exact ⟨i, by simp, upperDistance_accepts F (centers i) x R hR hi⟩
  obtain ⟨i, _, hi, he⟩ := step_selected F centers inverse ((R / 16)^2) fallback (List.finRange t) x hw
  exact ⟨i, he, upperDistance_sound F (centers i) x R hR hi⟩

end AmplitudeNorm.ContractingStepMachine
