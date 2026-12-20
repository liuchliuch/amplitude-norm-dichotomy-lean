import AmplitudeNorm.CircuitPathExpansion

/-! Nonzero separation from integer coordinates, using actual Cramer bounds. -/
noncomputable section
open scoped BigOperators
open Matrix
namespace AmplitudeNorm
open PlanarHom.IntegerCoordinateBounds PlanarHom.FieldCoordinateCertificates
open PlanarHom.IntegerLinearSystemBounds

/-- Fixed cleared structure constants, distinct from the gate-entry alphabet. -/
def Library.clearedBasis (G : Library) :
    ClearedCoordinates G.fieldBasis (fun k => G.fieldBasis k) :=
  Classical.choice (exists_clearedCoordinates G.fieldBasis (fun k => G.fieldBasis k))

/-- A library-only bound on the integral structure constants and unit vector. -/
def Library.structureBound (G : Library) : ℕ :=
  transitionBound G.clearedBasis + (∑ i, (G.clearedBasis.initial i).natAbs) + 1

def Library.basisNormSum (G : Library) : ℝ :=
  ∑ i, ‖(G.fieldBasis i : ℂ)‖

/-- Cramer's rule bounds every coordinate of an inverse by a fixed-degree
polynomial in a common bound on the integer matrix and right-hand side. -/
theorem Library.inverse_coordinate_bound (G : Library) {x : G.fixedField}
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
theorem Library.norm_le_coordinates (G : Library) (x : G.fixedField) (R : ℝ)
    (hR : ∀ i, |(G.fieldCoordinates x i : ℝ)| ≤ R) :
    ‖(x : ℂ)‖ ≤ R * G.basisNormSum := by
  have heq : (x : ℂ) = ∑ i, (G.fieldCoordinates x i : ℂ) * (G.fieldBasis i : ℂ) := by
    have h := congrArg (fun z : G.fixedField => (z : ℂ)) (G.fieldBasis.sum_equivFun x)
    simpa [Library.fieldCoordinates, Algebra.smul_def] using h.symm
  rw [heq, Library.basisNormSum, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul, Complex.norm_ratCast]
  exact mul_le_mul_of_nonneg_right (hR i) (norm_nonneg _)

/-- Nonzero separation from genuine integral matrix bounds: the inverse norm is
bounded by a polynomial of degree equal to the fixed field dimension. -/
theorem Library.inverse_norm_bound (G : Library) {x : G.fixedField}
    (a : Certificate G.fieldBasis x) (hx : x ≠ 0) (B : ℕ)
    (hH : ∀ i j, (integerMultiplicationMatrix G.fieldBasis G.clearedBasis a i j).natAbs ≤ B)
    (hb : ∀ i, ((a.denominator : ℤ) * G.clearedBasis.initial i).natAbs ≤ B) :
    ‖((x⁻¹ : G.fixedField) : ℂ)‖ ≤
      (G.fieldDimension.factorial * B ^ G.fieldDimension : ℕ) * G.basisNormSum :=
  G.norm_le_coordinates _ _ (G.inverse_coordinate_bound a hx B hH hb)

theorem Library.transition_le_structureBound (G : Library) (k i j : Fin G.fieldDimension) :
    (G.clearedBasis.transition k i j).natAbs ≤ G.structureBound := by
  exact (transition_entry_le_bound G.fieldBasis G.clearedBasis k i j).trans
    (by unfold Library.structureBound; omega)

theorem Library.initial_le_structureBound (G : Library) (i : Fin G.fieldDimension) :
    (G.clearedBasis.initial i).natAbs ≤ G.structureBound := by
  have h := Finset.single_le_sum (fun j _ => Nat.zero_le (G.clearedBasis.initial j).natAbs)
    (Finset.mem_univ i)
  exact h.trans (by unfold Library.structureBound; omega)

/-- The integer multiplication matrix is bounded by dimension times the
coordinate numerator bound times a library-only constant. -/
theorem Library.integerMultiplicationMatrix_bound (G : Library) {x : G.fixedField}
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
theorem Library.inverse_norm_bound_of_certificate (G : Library) {x : G.fixedField}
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
theorem Library.norm_separation_of_certificate (G : Library) {x : G.fixedField}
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

/-- The explicit path expansion supplies the separation theorem's certificate. -/
def Circuit.pathCertificate {G : Library} {n : ℕ} (C : Circuit G n) (x y : Bits n) :
    Certificate G.fieldBasis (C.fieldEval y x) where
  denominator := G.clearedEntries.denominator ^ (C.length + 1)
  denominator_pos := pow_pos G.clearedEntries.denominator_pos _
  numerator := C.pathNumerator x y
  spec := by
    intro i
    have h := C.coordinates_pathNumerator x y i
    have hD : (G.clearedEntries.denominator : ℚ) ≠ 0 := by
      exact_mod_cast G.clearedEntries.denominator_pos.ne'
    have he := (eq_div_iff (pow_ne_zero _ hD)).mp h
    simpa only [Nat.cast_pow, mul_comm, Library.fieldCoordinates] using he

/-- An explicit inverse-exponential lower bound for every nonzero literal
circuit amplitude. This does not enumerate paths in polynomial time and does
not supply a root-isolation or relative approximation machine. -/
theorem Circuit.nonzero_norm_separation {G : Library} {n : ℕ} (C : Circuit G n)
    (x y : Bits n) (hne : C.eval y x ≠ 0) :
    1 / ((G.fieldDimension.factorial *
      ((G.fieldDimension * ((2 ^ n) ^ C.length *
          growthConstant G.clearedEntries ^ (C.length + 1)) +
        G.clearedEntries.denominator ^ (C.length + 1)) * G.structureBound) ^
          G.fieldDimension : ℕ) * G.basisNormSum) ≤ ‖C.eval y x‖ := by
  have hx : C.fieldEval y x ≠ 0 := by
    intro h
    apply hne
    exact congrArg (fun z : G.fixedField => (z : ℂ)) h
  exact G.norm_separation_of_certificate (C.pathCertificate x y) hx _ (C.pathNumerator_bound x y)

end AmplitudeNorm
