import AmplitudeNorm.OracleDeamplification
import AmplitudeNorm.DataFieldRelativeModulus

/-! Numerical normalization may use any one fixed algebraic data field. It need
not equal the physical library's gate-entry field, and it adds no physical gates. -/
namespace AmplitudeNorm.DataFieldOracleDeamplification
open PlanarHom PlanarHom.Complexity PlanarHom.ArithmeticCircuitPrimitives
open PlanarHom.Complexity.PairProjectionMachines OracleDeamplification

/-- The scalar-modulus routine is itself the proved fixed-field FP algorithm,
not an additional efficient-arithmetic hypothesis. -/
noncomputable def fieldPostprocess (G : AlgebraicDataField) (t : ℕ)
    (p : ℚ × (ℚ × G.fixedField)) : ℚ :=
  postprocess t (p.1, p.2.1, G.relativeModulusAlgorithm.approximate p.2.2 7)

noncomputable def fieldEncoding (G : AlgebraicDataField) : BitEncoding (ℚ × (ℚ × G.fixedField)) :=
  BitEncoding.rat.prod (BitEncoding.rat.prod G.fieldEncoding)

theorem fp_fieldPostprocess (G : AlgebraicDataField) (t : ℕ) :
    FP (fieldEncoding G) BitEncoding.rat (fieldPostprocess G t) := by
  have hD := fp_fst BitEncoding.rat (BitEncoding.rat.prod G.fieldEncoding)
  have hv := fp_snd BitEncoding.rat (BitEncoding.rat.prod G.fieldEncoding)
  have hq := hv.comp (fp_fst _ _)
  have hlam := hv.comp (fp_snd _ _)
  have hell := (hlam.pair (fp_const _ BitEncoding.unaryNat 7)).comp G.relativeModulus_fp
  exact (hD.pair (hq.pair hell)).comp (fp_postprocess t)

theorem fieldPostprocess_factor (G : AlgebraicDataField) (t : ℕ) (ht : 1 ≤ t)
    (D q : ℚ) (hD : 0 ≤ D) (lam : G.fixedField) (hlam : lam ≠ 0)
    (a : ℂ) (ha : a ≠ 0) (K : ℝ) (hK : 0 < K)
    (hamp : K ≤ (33 / 32 : ℝ) ^ t)
    (hl : ‖a‖ ^ t / K ≤ (q : ℝ)) (hu : (q : ℝ) ≤ K * ‖a‖ ^ t) :
    (fieldPostprocess G t (D, q, lam) : ℝ) / (17 / 16) ≤ (D : ℝ) * ‖a‖ / ‖(lam : ℂ)‖ ∧
      (D : ℝ) * ‖a‖ / ‖(lam : ℂ)‖ ≤ (17 / 16) * (fieldPostprocess G t (D, q, lam) : ℝ) := by
  have hlam' : (lam : ℂ) ≠ 0 := by
    intro h
    apply hlam
    exact Subtype.ext h
  apply postprocess_factor t ht D q _ hD ‖a‖ K ‖(lam : ℂ)‖
    (norm_pos_iff.mpr ha) hK (norm_pos_iff.mpr hlam') hamp hl hu
  simpa only [show (2 : ℝ)^7 = 128 by norm_num] using G.relativeModulus_relative_error lam 7

/-- Directly consume the original nonzero norm-approximation relation at the
amplified physical amplitude b. Its tensor semantics supplies hpower upstream. -/
theorem fieldPostprocess_factor_of_normApprox (G : AlgebraicDataField) (t : ℕ) (ht : 1 ≤ t)
    (D q : ℚ) (hD : 0 ≤ D) (lam : G.fixedField) (hlam : lam ≠ 0)
    (a b : ℂ) (ha : a ≠ 0) (hpower : ‖b‖ = ‖a‖ ^ t)
    (K : ℝ) (hK : 0 < K) (hamp : K ≤ (33 / 32 : ℝ) ^ t)
    (hquery : NormApprox K b q) :
    b ≠ 0 ∧ 0 < q ∧
      (fieldPostprocess G t (D, q, lam) : ℝ) / (17 / 16) ≤ (D : ℝ) * ‖a‖ / ‖(lam : ℂ)‖ ∧
      (D : ℝ) * ‖a‖ / ‖(lam : ℂ)‖ ≤ (17 / 16) * (fieldPostprocess G t (D, q, lam) : ℝ) := by
  have hA := norm_pos_iff.mpr ha
  have hb : b ≠ 0 := norm_pos_iff.mp (by rw [hpower]; exact pow_pos hA t)
  have hbounds := hquery.2 hb
  rw [hpower] at hbounds
  exact ⟨hb, oracle_answer_positive t ‖a‖ K hA hK q hbounds.1,
    fieldPostprocess_factor G t ht D q hD lam hlam a ha K hK hamp hbounds.1 hbounds.2⟩

end AmplitudeNorm.DataFieldOracleDeamplification
