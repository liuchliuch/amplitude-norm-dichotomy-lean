import AmplitudeNorm.FixedFieldRelativeModulus

/-! Fixed-field multiplicative approximation with an actual binary output bound.
Precision depends only on K; no promise is imposed on a zero input. -/
noncomputable section
namespace AmplitudeNorm.RelationalOracle
open PlanarHom.Complexity PlanarHom.MachineComposition

/-- Every fixed multiplicative accuracy admits a total rational approximation
whose canonical binary code has polynomial length in the field input code. -/
theorem exists_bounded_norm_approximation (G : Library) (K : ℝ) (hK : 1 < K) :
    ∃ (f : G.fixedField → ℚ) (p : Polynomial ℕ),
      (∀ x : G.fixedField, NormApprox K (x : ℂ) (f x)) ∧
      ∀ x, (BitEncoding.rat.encode (f x)).length ≤
        p.eval (G.fieldEncoding.encode x).length := by
  have hK0 : 0 < K := lt_trans zero_lt_one hK
  have he : 0 < min (1 - 1 / K) (K - 1) := by
    apply lt_min
    · have hi : 1 / K < 1 := (div_lt_one hK0).mpr hK
      linarith
    · linarith
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1 / 2 : ℝ) < 1)
  have hs₁ : (1 / 2 : ℝ) ^ s ≤ 1 - 1 / K :=
    hs.le.trans (min_le_left _ _)
  have hs₂ : (1 / 2 : ℝ) ^ s ≤ K - 1 :=
    hs.le.trans (min_le_right _ _)
  obtain ⟨f, hf, hn, _, herr⟩ := G.relativeModulus_bit_model
  let M := Classical.choice hf
  refine ⟨fun x => f x s,
    (outputLengthPolynomial M).comp
      (Polynomial.C 2 * Polynomial.X +
        Polynomial.C ((BitEncoding.unaryNat.encode s).length + 1)), ?_, ?_⟩
  · intro x
    refine ⟨hn x s, fun _ => ?_⟩
    have he' := (abs_le.mp (herr x s))
    have hh : ‖(x : ℂ)‖ / (2 : ℝ) ^ s =
        ‖(x : ℂ)‖ * (1 / 2 : ℝ) ^ s := by rw [div_pow, one_pow]; ring
    rw [hh] at he'
    have h₁ := mul_le_mul_of_nonneg_left hs₁ (norm_nonneg (x : ℂ))
    have h₂ := mul_le_mul_of_nonneg_left hs₂ (norm_nonneg (x : ℂ))
    constructor
    · have hd : ‖(x : ℂ)‖ / K = ‖(x : ℂ)‖ * (1 / K) := by ring
      rw [hd]
      nlinarith [he'.1]
    · nlinarith [he'.2]
  · intro x
    have ho := encoded_output_length_le M (x, s)
    simpa only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, BitEncoding.prod_length, Nat.add_assoc]
      using ho

end AmplitudeNorm.RelationalOracle
