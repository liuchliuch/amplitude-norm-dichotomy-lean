import AmplitudeNorm.AlgebraicDataField

/-! Nonzero separation from integer coordinates, using actual Cramer bounds. -/
noncomputable section
open scoped BigOperators
open Matrix
namespace AmplitudeNorm
open PlanarHom.IntegerCoordinateBounds PlanarHom.FieldCoordinateCertificates
open PlanarHom.IntegerLinearSystemBounds

/-- Fixed cleared structure constants, distinct from the gate-entry alphabet. -/
def AlgebraicDataField.clearedBasis (G : AlgebraicDataField) :
    ClearedCoordinates G.fieldBasis (fun k => G.fieldBasis k) :=
  Classical.choice (exists_clearedCoordinates G.fieldBasis (fun k => G.fieldBasis k))

/-- A library-only bound on the integral structure constants and unit vector. -/
def AlgebraicDataField.structureBound (G : AlgebraicDataField) : ℕ :=
  transitionBound G.clearedBasis + (∑ i, (G.clearedBasis.initial i).natAbs) + 1

def AlgebraicDataField.basisNormSum (G : AlgebraicDataField) : ℝ :=
  ∑ i, ‖(G.fieldBasis i : ℂ)‖

/-- Cramer's rule bounds every coordinate of an inverse by a fixed-degree
polynomial in a common bound on the integer matrix and right-hand side. -/
theorem AlgebraicDataField.inverse_coordinate_bound (G : AlgebraicDataField) {x : G.fixedField}
    (a : Certificate G.fieldBasis x) (hx : x ≠ 0) (B : ℕ)
    (hH : ∀ i j, (integerMultiplicationMatrix G.fieldBasis G.clearedBasis a i j).natAbs ≤ B)
    (hb : ∀ i, ((a.denominator : ℤ) * G.clearedBasis.initial i).natAbs ≤ B)
    (i : Fin G.fieldDimension) :
    |(G.fieldCoordinates x⁻¹ i : ℝ)| ≤ (G.fieldDimension.factorial * B ^ G.fieldDimension : ℕ) := by
  obtain ⟨z, d, hd, heq, hz, _⟩ := solution_representatives
    (integerMultiplicationMatrix G.fieldBasis G.clearedBasis a)
    (fun j => (a.denominator : ℤ) * G.clearedBasis.initial j)
    (G.fieldCoordinates x⁻¹)
    (integerMultiplicationMatrix_det_ne_zero G.fieldBasis G.clearedBasis a hx)
    (inverse_coordinate_system G.fieldBasis G.clearedBasis a hx) B hH hb i
  rw [heq, Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    abs_div, abs_of_pos (by exact_mod_cast hd : (0 : ℝ) < d)]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hz' : |(z : ℝ)| ≤ (G.fieldDimension.factorial * B ^ G.fieldDimension : ℕ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hz
  exact (div_le_self (abs_nonneg _) hd1).trans hz'

/-- Norm controlled by the actual rational basis coordinates under the complex embedding. -/
theorem AlgebraicDataField.norm_le_coordinates (G : AlgebraicDataField) (x : G.fixedField) (R : ℝ)
    (hR : ∀ i, |(G.fieldCoordinates x i : ℝ)| ≤ R) :
    ‖(x : ℂ)‖ ≤ R * G.basisNormSum := by
  have heq : (x : ℂ) = ∑ i, (G.fieldCoordinates x i : ℂ) * (G.fieldBasis i : ℂ) := by
    have h := congrArg (fun z : G.fixedField => (z : ℂ)) (G.fieldBasis.sum_equivFun x)
    simpa [AlgebraicDataField.fieldCoordinates, Algebra.smul_def] using h.symm
  rw [heq, AlgebraicDataField.basisNormSum, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul, Complex.norm_ratCast]
  exact mul_le_mul_of_nonneg_right (hR i) (norm_nonneg _)

/-- Nonzero separation from genuine integral matrix bounds: the inverse norm is
bounded by a polynomial of degree equal to the fixed field dimension. -/
theorem AlgebraicDataField.inverse_norm_bound (G : AlgebraicDataField) {x : G.fixedField}
    (a : Certificate G.fieldBasis x) (hx : x ≠ 0) (B : ℕ)
    (hH : ∀ i j, (integerMultiplicationMatrix G.fieldBasis G.clearedBasis a i j).natAbs ≤ B)
    (hb : ∀ i, ((a.denominator : ℤ) * G.clearedBasis.initial i).natAbs ≤ B) :
    ‖((x⁻¹ : G.fixedField) : ℂ)‖ ≤
      (G.fieldDimension.factorial * B ^ G.fieldDimension : ℕ) * G.basisNormSum :=
  G.norm_le_coordinates _ _ (G.inverse_coordinate_bound a hx B hH hb)

theorem AlgebraicDataField.transition_le_structureBound (G : AlgebraicDataField) (k i j : Fin G.fieldDimension) :
    (G.clearedBasis.transition k i j).natAbs ≤ G.structureBound := by
  exact (transition_entry_le_bound G.fieldBasis G.clearedBasis k i j).trans
    (by unfold AlgebraicDataField.structureBound; omega)

theorem AlgebraicDataField.initial_le_structureBound (G : AlgebraicDataField) (i : Fin G.fieldDimension) :
    (G.clearedBasis.initial i).natAbs ≤ G.structureBound := by
  have h := Finset.single_le_sum (fun j _ => Nat.zero_le (G.clearedBasis.initial j).natAbs)
    (Finset.mem_univ i)
  exact h.trans (by unfold AlgebraicDataField.structureBound; omega)

/-- The integer multiplication matrix is bounded by dimension times the
coordinate numerator bound times a library-only constant. -/
theorem AlgebraicDataField.integerMultiplicationMatrix_bound (G : AlgebraicDataField) {x : G.fixedField}
    (a : Certificate G.fieldBasis x) (M : ℕ) (ha : ∀ i, (a.numerator i).natAbs ≤ M)
    (i j : Fin G.fieldDimension) :
    (integerMultiplicationMatrix G.fieldBasis G.clearedBasis a i j).natAbs ≤
      G.fieldDimension * M * G.structureBound := by
  unfold integerMultiplicationMatrix
  apply (natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ k : Fin G.fieldDimension, M * G.structureBound := by
      apply Finset.sum_le_sum
      intro k _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (ha k) (G.transition_le_structureBound k i j)
    _ = _ := by simp [Nat.mul_assoc]

/-- A fixed-degree polynomial bound on inverse magnitude from an arbitrary
exact integer-coordinate certificate. All matrix bounds are discharged here. -/
theorem AlgebraicDataField.inverse_norm_bound_of_certificate (G : AlgebraicDataField) {x : G.fixedField}
    (a : Certificate G.fieldBasis x) (hx : x ≠ 0) (M : ℕ)
    (ha : ∀ i, (a.numerator i).natAbs ≤ M) :
    ‖((x⁻¹ : G.fixedField) : ℂ)‖ ≤
      (G.fieldDimension.factorial *
        ((G.fieldDimension * M + a.denominator) * G.structureBound) ^ G.fieldDimension : ℕ) *
          G.basisNormSum := by
  apply G.inverse_norm_bound a hx
  · intro i j
    exact (G.integerMultiplicationMatrix_bound a M ha i j).trans
      (by rw [Nat.add_mul]; omega)
  · intro i
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left a.denominator (G.initial_le_structureBound i)).trans
      (by rw [Nat.add_mul]; omega)

/-- Genuine nonzero separation. The lower bound is the reciprocal of a
fixed-degree polynomial in the numerator height and common denominator. -/
theorem AlgebraicDataField.norm_separation_of_certificate (G : AlgebraicDataField) {x : G.fixedField}
    (a : Certificate G.fieldBasis x) (hx : x ≠ 0) (M : ℕ)
    (ha : ∀ i, (a.numerator i).natAbs ≤ M) :
    1 / ((G.fieldDimension.factorial *
        ((G.fieldDimension * M + a.denominator) * G.structureBound) ^ G.fieldDimension : ℕ) *
          G.basisNormSum) ≤ ‖(x : ℂ)‖ := by
  have h := G.inverse_norm_bound_of_certificate a hx M ha
  have hx' : (x : ℂ) ≠ 0 := by
    intro hzero
    apply hx
    apply Subtype.ext
    exact hzero
  have hn : 0 < ‖(x : ℂ)‖ := norm_pos_iff.mpr hx'
  have he : ‖((x⁻¹ : G.fixedField) : ℂ)‖ = 1 / ‖(x : ℂ)‖ := by
    simp [norm_inv, one_div]
  rw [he] at h
  have hpos := (one_div_pos.mpr hn).trans_le h
  apply (div_le_iff₀ hpos).mpr
  simpa only [mul_comm] using (div_le_iff₀ hn).mp h


end AmplitudeNorm
