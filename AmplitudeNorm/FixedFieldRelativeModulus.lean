import AmplitudeNorm.FieldEncodingHeight

/-! Unconditional fixed-number-field relative-modulus approximation in the
binary bit model. Precision is unary; zero is returned exactly. Fixed basis and
algebraic isolation data depend on the library only, not on the input element. -/
noncomputable section
namespace AmplitudeNorm
open FixedFieldModulusMachine

/-- Every finite algebraic gate library has an actual TM2 polynomial-time
relative-modulus algorithm for its common number field. -/
def Library.relativeModulusAlgorithm (G : Library) : RelativeModulusAlgorithm G :=
  algorithmOfHeightBound G
    (Classical.choose (FieldEncodingHeight.exists_errorEnvelope_inverse_bound G))
    (Classical.choose_spec (FieldEncodingHeight.exists_errorEnvelope_inverse_bound G))

/-- The final interface uses canonical binary field coordinates and unary s;
it returns a nonnegative rational with relative error at most 2⁻ˢ. -/
theorem Library.relativeModulus_bit_model (G : Library) :
    ∃ f : G.fixedField → ℕ → ℚ,
      PlanarHom.Complexity.FP
        (G.fieldEncoding.prod PlanarHom.Complexity.BitEncoding.unaryNat)
        PlanarHom.Complexity.BitEncoding.rat
        (fun p : G.fixedField × ℕ => f p.1 p.2) ∧
      (∀ x s, 0 ≤ f x s) ∧ (∀ s, f 0 s = 0) ∧
      (∀ x s, |(f x s : ℝ) - ‖(x : ℂ)‖| ≤ ‖(x : ℂ)‖ / (2 : ℝ) ^ s) :=
  ⟨G.relativeModulusAlgorithm.approximate, G.relativeModulusAlgorithm.polytime,
    G.relativeModulusAlgorithm.nonnegative, G.relativeModulusAlgorithm.zero_exact,
    G.relativeModulusAlgorithm.relative_error⟩

theorem Library.relativeModulus_fp (G : Library) :
    PlanarHom.Complexity.FP
      (G.fieldEncoding.prod PlanarHom.Complexity.BitEncoding.unaryNat)
      PlanarHom.Complexity.BitEncoding.rat
      (fun p : G.fixedField × ℕ => G.relativeModulusAlgorithm.approximate p.1 p.2) :=
  G.relativeModulusAlgorithm.polytime

theorem Library.relativeModulus_nonnegative (G : Library) (x : G.fixedField) (s : ℕ) :
    0 ≤ G.relativeModulusAlgorithm.approximate x s :=
  G.relativeModulusAlgorithm.nonnegative x s

@[simp] theorem Library.relativeModulus_zero (G : Library) (s : ℕ) :
    G.relativeModulusAlgorithm.approximate 0 s = 0 :=
  G.relativeModulusAlgorithm.zero_exact s

theorem Library.relativeModulus_relative_error (G : Library) (x : G.fixedField) (s : ℕ) :
    |(G.relativeModulusAlgorithm.approximate x s : ℝ) - ‖(x : ℂ)‖| ≤
      ‖(x : ℂ)‖ / (2 : ℝ) ^ s :=
  G.relativeModulusAlgorithm.relative_error x s

end AmplitudeNorm
