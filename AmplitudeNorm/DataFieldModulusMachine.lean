import AmplitudeNorm.RationalSquareRootMachine
import AmplitudeNorm.DataFieldSeparation
import AmplitudeNorm.DataFieldBisectionMachine
import PlanarHom.UnaryPolynomialMachines

/-! Actual rational-output modulus machines. The additive error bound is proved
for the complete machine; precision selection is tracked explicitly. -/
noncomputable section
namespace AmplitudeNorm.DataFieldModulusMachine
open scoped BigOperators
open DataFieldApproximation DataFieldBisectionMachine
open PlanarHom PlanarHom.Complexity PlanarHom.ArithmeticCircuitPrimitives
open PlanarHom.Complexity.PairProjectionMachines

abbrev pairApprox (G : AlgebraicDataField) (x : G.fixedField) (k : ℕ) : ℚ × ℚ :=
  (approximateReal G x k, approximateImag G x k)

def raw (G : AlgebraicDataField) (x : G.fixedField) (k : ℕ) : ℚ :=
  RationalSquareRootMachine.modulus (pairApprox G x k) k

theorem fp_raw (G : AlgebraicDataField) : FP (G.fieldEncoding.prod BitEncoding.unaryNat) BitEncoding.rat
    (fun p : G.fixedField × ℕ => raw G p.1 p.2) :=
  ((fp_approximatePair G).pair (fp_snd _ _)).comp RationalSquareRootMachine.fp_modulus

theorem raw_error (G : AlgebraicDataField) (x : G.fixedField) (k : ℕ) :
    |(raw G x k : ℝ) - ‖(x : ℂ)‖| ≤
      (errorWeight G x + (RationalSquareRootMachine.scale (pairApprox G x k) : ℝ)) /
        (2 : ℝ) ^ k := by
  have h₁ := RationalSquareRootMachine.modulus_error (pairApprox G x k) k
  have h₂ := approximateComplex_modulus_error G x k
  have he : RationalSquareRootMachine.complexValue (pairApprox G x k) = approximateComplex G x k := rfl
  rw [he] at h₁
  calc
    _ ≤ |(raw G x k : ℝ) - ‖approximateComplex G x k‖| +
        |‖approximateComplex G x k‖ - ‖(x : ℂ)‖| := abs_sub_le _ _ _
    _ ≤ _ := by simpa only [raw, add_div, add_comm] using add_le_add h₁ h₂

/-- Precision selection is an explicit numerical obligation, not a machine oracle. -/
theorem raw_relative_of_precision (G : AlgebraicDataField) {x : G.fixedField} (k s : ℕ)
    (hprec : (errorWeight G x + (RationalSquareRootMachine.scale (pairApprox G x k) : ℝ)) /
      (2 : ℝ) ^ k ≤ ‖(x : ℂ)‖ / (2 : ℝ) ^ s) :
    |(raw G x k : ℝ) - ‖(x : ℂ)‖| ≤ ‖(x : ℂ)‖ / (2 : ℝ) ^ s :=
  (raw_error G x k).trans hprec

/-- Zero is decided by the actual canonical-coordinate equality machine. -/
def output (G : AlgebraicDataField) [DecidableEq G.fixedField] (x : G.fixedField) (k : ℕ) : ℚ :=
  if x = 0 then 0 else raw G x k

theorem fp_output (G : AlgebraicDataField) [DecidableEq G.fixedField] :
    FP (G.fieldEncoding.prod BitEncoding.unaryNat) BitEncoding.rat
      (fun p : G.fixedField × ℕ => output G p.1 p.2) := by
  have hz : FP (G.fieldEncoding.prod BitEncoding.unaryNat) BitEncoding.bool
      (fun p : G.fixedField × ℕ => decide (p.1 = 0)) := (((fp_fst G.fieldEncoding BitEncoding.unaryNat).pair
    (fp_const _ G.fieldEncoding 0)).comp (G.fp_field_equality)).congr
      (fun p => by simp only [Function.comp_apply])
  exact hz.ite (fp_const _ _ 0) (fp_raw G)

@[simp] theorem output_zero (G : AlgebraicDataField) [DecidableEq G.fixedField] (k : ℕ) :
    output G 0 k = 0 := by simp [output]

theorem errorWeight_nonneg (G : AlgebraicDataField) (x : G.fixedField) : 0 ≤ errorWeight G x := by
  have h := approximateComplex_error G x 0
  simp only [pow_zero, div_one] at h
  exact (norm_nonneg _).trans h

/-- Uniform in the iteration count, so a single encoded-input height bound
controls every later precision choice. -/
theorem scale_bound (G : AlgebraicDataField) (x : G.fixedField) (k : ℕ) :
    (RationalSquareRootMachine.scale (pairApprox G x k) : ℝ) ≤
      1 + (‖(x : ℂ)‖ + errorWeight G x) ^ 2 := by
  have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have herr := (approximateComplex_error G x k).trans
    (div_le_self (errorWeight_nonneg G x) hpow)
  have hn : ‖approximateComplex G x k‖ ≤ ‖(x : ℂ)‖ + errorWeight G x := by
    have h := norm_add_le (approximateComplex G x k - (x : ℂ)) (x : ℂ)
    simp only [sub_add_cancel] at h
    linarith
  have he : (RationalSquareRootMachine.scale (pairApprox G x k) : ℝ) =
      1 + ‖approximateComplex G x k‖ ^ 2 := by
    rw [Complex.sq_norm]
    simp [RationalSquareRootMachine.scale, RationalSquareRootMachine.squared,
      approximateComplex, pairApprox, Complex.normSq_apply]
  rw [he]
  nlinarith [norm_nonneg (approximateComplex G x k), norm_nonneg (x : ℂ), errorWeight_nonneg G x]

def errorEnvelope (G : AlgebraicDataField) (x : G.fixedField) : ℝ :=
  errorWeight G x + 1 + (‖(x : ℂ)‖ + errorWeight G x) ^ 2

theorem raw_error_envelope (G : AlgebraicDataField) (x : G.fixedField) (k : ℕ) :
    |(raw G x k : ℝ) - ‖(x : ℂ)‖| ≤ errorEnvelope G x / (2 : ℝ) ^ k :=
  (raw_error G x k).trans (div_le_div_of_nonneg_right
    (by dsimp [errorEnvelope]; linarith [scale_bound G x k]) (by positivity))

def precision (G : AlgebraicDataField) (C : ℕ) (x : G.fixedField) (s : ℕ) : ℕ :=
  C * ((G.fieldEncoding.encode x).length + 1) + s

theorem fp_precision (G : AlgebraicDataField) (C : ℕ) :
    FP (G.fieldEncoding.prod BitEncoding.unaryNat) BitEncoding.unaryNat
      (fun p : G.fixedField × ℕ => precision G C p.1 p.2) := by
  have hlen : FP (G.fieldEncoding.prod BitEncoding.unaryNat) BitEncoding.unaryNat
      (fun p : G.fixedField × ℕ => (G.fieldEncoding.encode p.1).length) :=
    (fp_fst _ _).comp ⟨InputLengthMachine.computer G.fieldEncoding⟩
  have hbase := hlen.comp (UnaryPolynomialMachines.fp_eval
    (Polynomial.C C * (Polynomial.X + Polynomial.C 1)))
  exact ((hbase.pair (fp_snd _ _)).comp UnaryPolynomialMachines.fp_add).congr
    (fun p => by simp [precision])

def selectedOutput (G : AlgebraicDataField) [DecidableEq G.fixedField] (C : ℕ)
    (x : G.fixedField) (s : ℕ) : ℚ := output G x (precision G C x s)

/-- Linear unary precision is physically computed from the input's actual
binary code length and its unary requested accuracy. -/
theorem fp_selectedOutput (G : AlgebraicDataField) [DecidableEq G.fixedField] (C : ℕ) :
    FP (G.fieldEncoding.prod BitEncoding.unaryNat) BitEncoding.rat
      (fun p : G.fixedField × ℕ => selectedOutput G C p.1 p.2) :=
  ((fp_fst _ _).pair (fp_precision G C)).comp (fp_output G)

/-- Generic closure of the relative-error argument once the separately proved
encoded-height bound supplies the fixed library constant C. -/
theorem selectedOutput_relative (G : AlgebraicDataField) [DecidableEq G.fixedField]
    (C : ℕ) (hC : ∀ x : G.fixedField, x ≠ 0 →
      errorEnvelope G x * ‖((x⁻¹ : G.fixedField) : ℂ)‖ ≤
        (2 : ℝ) ^ (C * ((G.fieldEncoding.encode x).length + 1)))
    (x : G.fixedField) (s : ℕ) :
    |(selectedOutput G C x s : ℝ) - ‖(x : ℂ)‖| ≤ ‖(x : ℂ)‖ / (2 : ℝ) ^ s := by
  by_cases hx : x = 0
  · subst x
    simp [selectedOutput, output]
  · have h := hC x hx
    have hx' : (x : ℂ) ≠ 0 := by
      intro hz
      apply hx
      apply Subtype.ext
      exact hz
    have hn : 0 < ‖(x : ℂ)‖ := norm_pos_iff.mpr hx'
    have hb : errorEnvelope G x ≤
        (2 : ℝ) ^ (C * ((G.fieldEncoding.encode x).length + 1)) * ‖(x : ℂ)‖ := by
      simpa only [IntermediateField.coe_inv, norm_inv, ← div_eq_mul_inv] using
        (div_le_iff₀ hn).mp (by simpa only [IntermediateField.coe_inv, norm_inv, ← div_eq_mul_inv] using h)
    simp only [selectedOutput, output, if_neg hx]
    apply (raw_error_envelope G x _).trans
    rw [precision, pow_add]
    apply (div_le_div_iff₀ (mul_pos (by positivity) (by positivity)) (by positivity)).mpr
    have ht := mul_le_mul_of_nonneg_right hb (show (0 : ℝ) ≤ 2 ^ s by positivity)
    nlinarith

theorem selectedOutput_nonneg (G : AlgebraicDataField) [DecidableEq G.fixedField]
    (C : ℕ) (x : G.fixedField) (s : ℕ) : 0 ≤ selectedOutput G C x s := by
  unfold selectedOutput output
  split_ifs
  · exact le_rfl
  · exact RationalSquareRootMachine.modulus_nonneg _ _

/-- Complete bit-model specification: canonical rational output, actual TM2
polynomial time in field-code length plus unary accuracy, and relative error. -/
structure RelativeModulusAlgorithm (G : AlgebraicDataField) where
  approximate : G.fixedField → ℕ → ℚ
  polytime : FP (G.fieldEncoding.prod BitEncoding.unaryNat) BitEncoding.rat
    (fun p : G.fixedField × ℕ => approximate p.1 p.2)
  nonnegative : ∀ x s, 0 ≤ approximate x s
  zero_exact : ∀ s, approximate 0 s = 0
  relative_error : ∀ x s,
    |(approximate x s : ℝ) - ‖(x : ℂ)‖| ≤ ‖(x : ℂ)‖ / (2 : ℝ) ^ s

def algorithmOfHeightBound (G : AlgebraicDataField) (C : ℕ)
    (hC : ∀ x : G.fixedField, x ≠ 0 →
      errorEnvelope G x * ‖((x⁻¹ : G.fixedField) : ℂ)‖ ≤
        (2 : ℝ) ^ (C * ((G.fieldEncoding.encode x).length + 1))) :
    RelativeModulusAlgorithm G := by
  classical
  exact {
    approximate := selectedOutput G C
    polytime := fp_selectedOutput G C
    nonnegative := selectedOutput_nonneg G C
    zero_exact := fun s => by simp [selectedOutput]
    relative_error := selectedOutput_relative G C hC }

end AmplitudeNorm.DataFieldModulusMachine
