import AmplitudeNorm.CircuitPathExpansion
import AmplitudeNorm.OracleTotalityRecoveryCircuitSize
import PlanarHom.EncodingSizeBounds

/-! Polynomial canonical field-output length for literal physical amplitudes.
This is a size bound, not a polynomial-time exact simulation. -/
noncomputable section
namespace AmplitudeNorm.RelationalOracle
open PlanarHom.IntegerCoordinateBounds PlanarHom.EncodingSizeBounds

theorem circuit_field_encoding_length (G : Library) {n : ℕ} (C : Circuit G n)
    (x y : Bits n) :
    (G.fieldEncoding.encode (C.fieldEval y x)).length ≤
      (coordinateOutputPolynomial G.fieldDimension
        (2 * growthConstant G.clearedEntries) G.clearedEntries.denominator).eval
        ((n + 1) * (C.length + 1)) := by
  apply rational_coordinates_length_le (G.fieldCoordinates (C.fieldEval y x))
  intro i
  refine ⟨C.pathNumerator x y i,
    G.clearedEntries.denominator ^ (C.length + 1), ?_, ?_, ?_⟩
  · rw [C.coordinates_pathNumerator]
    rw [Rat.mkRat_eq_div]
    simp only [Nat.cast_pow]
  · apply (C.pathNumerator_bound x y i).trans
    have hn : n * C.length ≤ (n + 1) * (C.length + 1) := by nlinarith
    have hl : C.length + 1 ≤ (n + 1) * (C.length + 1) := by nlinarith
    have hg : 1 ≤ growthConstant G.clearedEntries := le_max_left _ _
    rw [← pow_mul, mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hn)
      (Nat.pow_le_pow_right hg hl)
  · exact Nat.pow_le_pow_right G.clearedEntries.denominator_pos
      (by nlinarith)

/-- The fixed-library polynomial after charging both width and gate count
against a common bit-length budget. -/
def exactValueOutputPolynomial (G : Library) : Polynomial ℕ :=
  (coordinateOutputPolynomial G.fieldDimension
    (2 * growthConstant G.clearedEntries) G.clearedEntries.denominator).comp
    ((Polynomial.X + 1) * (Polynomial.X + 1))

theorem circuit_field_encoding_length_of_size (G : Library) {n s : ℕ}
    (C : Circuit G n) (x y : Bits n) (hn : n ≤ s) (hC : C.length ≤ s) :
    (G.fieldEncoding.encode (C.fieldEval y x)).length ≤
      (exactValueOutputPolynomial G).eval s := by
  apply (circuit_field_encoding_length G C x y).trans
  simp only [exactValueOutputPolynomial, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  apply PlanarHom.MachineComposition.natPolynomial_monotone
  exact Nat.mul_le_mul (Nat.add_le_add_right hn 1) (Nat.add_le_add_right hC 1)

/-- All successfully decoded words, including noncanonical encodings, obey
one fixed-library polynomial bound on the exact amplitude coordinates. -/
theorem exactValue_encoding_bound (G : Library) (q : Word) (i : Instance G)
    (h : (physicalEncoding G).decode q = some i) :
    (G.fieldEncoding.encode (i.circuit.fieldEval i.output i.input)).length ≤
      (exactValueOutputPolynomial G).eval q.length :=
  circuit_field_encoding_length_of_size G i.circuit i.input i.output
    (OracleTotalityRecovery.decoded_width_le_length G q i h)
    (OracleTotalityRecovery.decoded_circuit_length_le_length G q i h)

theorem exists_exactValue_encoding_bound (G : Library) :
    ∃ p : Polynomial ℕ, ∀ q i, (physicalEncoding G).decode q = some i →
      (G.fieldEncoding.encode (i.circuit.fieldEval i.output i.input)).length ≤
        p.eval q.length :=
  ⟨exactValueOutputPolynomial G, exactValue_encoding_bound G⟩

end AmplitudeNorm.RelationalOracle
