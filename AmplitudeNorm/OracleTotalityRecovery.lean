import AmplitudeNorm.OracleTotalityRecoveryEncoding
import AmplitudeNorm.OracleTotalityRecoveryApproximation
import AmplitudeNorm.EncodingCircuit
import AmplitudeNorm.ZeroUnrestrictedOracle
import AmplitudeNorm.FixedFieldCoordinates
import PlanarHom.EncodingSizeBounds

/-! Assemble bounded rational answers into a total relation oracle.
No computational efficiency of the oracle is asserted or needed. -/
noncomputable section
namespace AmplitudeNorm.RelationalOracle

/-- Pointwise bounded answers for every decodable word give one total oracle
with the same global polynomial budget. Invalid words are unconstrained. -/
theorem exists_admissible_of_bounded_answers {G : Library} (E : Encoding G) (K : ℝ)
    (p : Polynomial ℕ)
    (h : ∀ q i, E.decode q = some i → ∃ z : ℚ,
      NormApprox K i.amplitude z ∧ (E.encodeRat z).length ≤ p.eval q.length) :
    ∃ oracle : Word → Word, AdmissibleWithBound E K p oracle := by
  classical
  have hex : ∀ q, ∃ a : Word, ∀ i, E.decode q = some i →
      (∃ z, E.decodeRat a = some z ∧ NormApprox K i.amplitude z) ∧
        a.length ≤ p.eval q.length := by
    intro q
    cases hd : E.decode q with
    | none => exact ⟨[], by intro i hi; simp at hi⟩
    | some i =>
      obtain ⟨z, hz, hl⟩ := h q i hd
      refine ⟨E.encodeRat z, ?_⟩
      intro j hj
      have hij : i = j := Option.some.inj hj
      subst j
      exact ⟨⟨z, E.faithfulRat z, hz⟩, hl⟩
  choose oracle ho using hex
  exact ⟨oracle, ⟨fun q i hi => (ho q i hi).1, fun q i hi => (ho q i hi).2⟩⟩

/-- Typed admissibility in particular gives unrestricted-zero admissibility. -/
theorem AdmissibleWithBound.nonzero {G : Library} {E : Encoding G} {K : ℝ}
    {p : Polynomial ℕ} {oracle : Word → Word}
    (h : AdmissibleWithBound E K p oracle) : NonzeroAdmissibleWithBound E K p oracle := by
  intro q i hi _
  exact ⟨h.1 q i hi, h.2 q i hi⟩

/-- Polynomial field-coordinate size and polynomial bounded approximation
compose to a polynomial-length total oracle on every decodable input word. -/
theorem exists_admissible_of_field_bounds (G : Library) (K : ℝ)
    (f : G.fixedField → ℚ) (p b : Polynomial ℕ)
    (hp : ∀ q i, (physicalEncoding G).decode q = some i →
      (G.fieldEncoding.encode (i.circuit.fieldEval i.output i.input)).length ≤ p.eval q.length)
    (hf : ∀ x : G.fixedField, NormApprox K (x : ℂ) (f x))
    (hb : ∀ x, (PlanarHom.Complexity.BitEncoding.rat.encode (f x)).length ≤
      b.eval (G.fieldEncoding.encode x).length) :
    ∃ oracle : Word → Word, AdmissibleWithBound (physicalEncoding G) K (b.comp p) oracle := by
  apply exists_admissible_of_bounded_answers
  intro q i hi
  refine ⟨f (i.circuit.fieldEval i.output i.input), ?_, ?_⟩
  · simpa [Instance.amplitude, Circuit.amplitude] using
      hf (i.circuit.fieldEval i.output i.input)
  · have h := (hb (i.circuit.fieldEval i.output i.input)).trans
      (PlanarHom.MachineComposition.natPolynomial_monotone b (hp q i hi))
    simpa [Polynomial.eval_comp, physicalEncoding, Encoding.ofCircuitCodec] using h

/-- The paper's polynomial-output relation is nonempty for every fixed
algebraic library and every fixed approximation factor greater than one. -/
theorem exists_admissible (G : Library) (K : ℝ) (hK : 1 < K) :
    ∃ (p : Polynomial ℕ) (oracle : Word → Word),
      AdmissibleWithBound (physicalEncoding G) K p oracle := by
  obtain ⟨p, hp⟩ := exists_exactValue_encoding_bound G
  obtain ⟨f, b, hf, hb⟩ := exists_bounded_norm_approximation G K hK
  obtain ⟨oracle, ho⟩ := exists_admissible_of_field_bounds G K f p b hp hf hb
  exact ⟨b.comp p, oracle, ho⟩

/-- In particular the oracle class quantified by the final hardness endpoint
has a total member with one uniform polynomial answer budget. -/
theorem exists_nonzeroAdmissible (G : Library) (K : ℝ) (hK : 1 < K) :
    ∃ (p : Polynomial ℕ) (oracle : Word → Word),
      NonzeroAdmissibleWithBound (physicalEncoding G) K p oracle := by
  obtain ⟨p, oracle, ho⟩ := exists_admissible G K hK
  exact ⟨p, oracle, ho.nonzero⟩

end AmplitudeNorm.RelationalOracle
