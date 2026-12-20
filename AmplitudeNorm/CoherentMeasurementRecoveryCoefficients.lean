import AmplitudeNorm.CoherentMeasurementRecoveryMinor

/-! Explicit homogeneous degree-two coefficient arrays for literal row minors.
These formulas hold over polynomial rings: the coefficients may still contain
all remaining boundaries and the free input. -/
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery

variable {R : Type*} [CommRing R]

/-- The three homogeneous coefficients of a two-by-two matrix pencil. -/
def minorCoefficients (A B : Matrix (Fin 2) (Fin 2) R) : Fin 3 → R :=
  ![A.det,
    A 0 0 * B 1 1 + B 0 0 * A 1 1 - A 0 1 * B 1 0 - B 0 1 * A 1 0,
    B.det]

/-- Exact degree-two reconstruction, before evaluating any coefficient. -/
theorem det_pencil_coefficients (A B : Matrix (Fin 2) (Fin 2) R) (x y : R) :
    (x • A + y • B).det =
      minorCoefficients A B 0 * x^2 + minorCoefficients A B 1 * x*y +
      minorCoefficients A B 2 * y^2 := by
  simp [minorCoefficients, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Nonvanishing of the symbolic minor produces an actual nonzero homogeneous
coefficient array, not a selected numerical value of the free input. -/
theorem minorCoefficients_ne_zero_of_det_pencil (A B : Matrix (Fin 2) (Fin 2) R)
    (x y : R) (h : (x • A + y • B).det ≠ 0) : minorCoefficients A B ≠ 0 := by
  intro hc
  apply h
  rw [det_pencil_coefficients, hc]
  simp

/-- Once coefficients are evaluated, the array is literally the binaryEval
representation consumed by generic measurement selection. -/
theorem binaryEval_two (c : Fin 3 → ℂ) (v : ℂ × ℂ) :
    ProjectiveGrid.binaryEval 2 c v = c 0*v.1^2 + c 1*v.1*v.2 + c 2*v.2^2 := by
  simp [ProjectiveGrid.binaryEval, Fin.sum_univ_succ]
  ring

theorem eval_minor_coefficients (φ : R →+* ℂ)
    (A B : Matrix (Fin 2) (Fin 2) R) (v : ℂ × ℂ) :
    (v.1 • A.map φ + v.2 • B.map φ).det =
      ProjectiveGrid.binaryEval 2 (fun i => φ (minorCoefficients A B i)) v := by
  rw [det_pencil_coefficients, binaryEval_two]
  congr 2 <;> simp [minorCoefficients, Matrix.det_fin_two]

end AmplitudeNorm.CoherentMeasurementRecovery
