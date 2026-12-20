import AmplitudeNorm

/-! Proofs of the eight independently stated comparison targets. -/

namespace AmplitudeNorm.PaperComparison
open PlanarHom.Complexity

theorem fixed_factor_magnitude_dichotomy :
    ∀ G : Library,
      (((∀ g, IsMonomial (G.matrix g)) ∨
        (∀ g, IsProductPreserving (G.matrix g)) ∨
        (∃ D : DiagonalUnaryFrame, ∀ g, IsClifford (D.conjugate (G.matrix g)))) →
        FP (RelationalOracle.circuitCodec G) G.fieldEncoding
          (fun i : RelationalOracle.Instance G =>
            i.circuit.fieldEval i.output i.input)) ∧
      (¬ ((∀ g, IsMonomial (G.matrix g)) ∨
        (∀ g, IsProductPreserving (G.matrix g)) ∨
        (∃ D : DiagonalUnaryFrame, ∀ g, IsClifford (D.conjugate (G.matrix g)))) →
        ∀ K : ℝ, 1 < K →
        ∀ f : List Bool → ℕ,
          Counting.Complexity.InSharpP (Computability.encodingList Bool) f →
          ∃ machine : RelationalOracle.Machine,
            RelationalOracle.ComputesUnrestrictedZero
              (RelationalOracle.physicalEncoding G) K machine
              (fun x => BitEncoding.nat.encode (f x))) := by
  change TargetStatement.AmplitudeNormDichotomy
  exact RecoveryOriginalDichotomy.amplitudeNormDichotomy

theorem total_norm_oracles :
    ∀ (G : Library) (K : ℝ), 1 < K →
      ∃ (p : Polynomial ℕ) (oracle : RelationalOracle.Word → RelationalOracle.Word),
        RelationalOracle.AdmissibleWithBound
          (RelationalOracle.physicalEncoding G) K p oracle := by
  exact RecoveryOriginalDichotomy.main_with_total_oracles.2

theorem positive_probability_hardness :
    ∀ G : Library,
      ¬ ((∀ g, IsMonomial (G.matrix g)) ∨
        (∀ g, IsProductPreserving (G.matrix g)) ∨
        (∃ D : DiagonalUnaryFrame, ∀ g, IsClifford (D.conjugate (G.matrix g)))) →
      ∀ K : ℝ, 1 < K →
      ∀ f : List Bool → ℕ,
        Counting.Complexity.InSharpP (Computability.encodingList Bool) f →
        ∃ m : RelationalOracle.Machine,
        ∀ p : Polynomial ℕ, ∃ t : Polynomial ℕ,
        ∀ oracle : RelationalOracle.Word → RelationalOracle.Word,
          (∀ q i, (RelationalOracle.physicalEncoding G).decode q = some i →
            0 < ‖i.amplitude‖ ^ 2 →
            (∃ z, BitEncoding.rat.decode (oracle q) = some z ∧
              0 ≤ z ∧ (i.amplitude ≠ 0 →
                ‖i.amplitude‖ ^ 2 / K ≤ (z : ℝ) ∧ (z : ℝ) ≤ K * ‖i.amplitude‖ ^ 2)) ∧
            (oracle q).length ≤ p.eval q.length) →
          ∀ x, ∃ steps cost qs,
            m.Run oracle (m.initial x) (m.final (BitEncoding.nat.encode (f x))) steps cost qs ∧
            cost ≤ t.eval x.length ∧ ∀ q a, (q, a) ∈ qs →
              ∃ i, (RelationalOracle.physicalEncoding G).decode q = some i ∧
                0 < ‖i.amplitude‖ ^ 2 := by
  exact Probability.hard

theorem total_probability_oracles :
    ∀ (G : Library) (K : ℝ), 1 < K →
      ∃ (p : Polynomial ℕ) (oracle : RelationalOracle.Word → RelationalOracle.Word),
        ∀ q i, (RelationalOracle.physicalEncoding G).decode q = some i →
          (∃ z, BitEncoding.rat.decode (oracle q) = some z ∧
            0 ≤ z ∧ (i.amplitude ≠ 0 →
              ‖i.amplitude‖ ^ 2 / K ≤ (z : ℝ) ∧ (z : ℝ) ≤ K * ‖i.amplitude‖ ^ 2)) ∧
          (oracle q).length ≤ p.eval q.length := by
  exact Probability.exists_admissible

theorem growing_factor_hardness :
    ∀ G : Library,
      ¬ ((∀ g, IsMonomial (G.matrix g)) ∨
        (∀ g, IsProductPreserving (G.matrix g)) ∨
        (∃ D : DiagonalUnaryFrame, ∀ g, IsClifford (D.conjugate (G.matrix g)))) →
      ∀ e : ℕ, 0 < e → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ f : List Bool → ℕ,
        Counting.Complexity.InSharpP (Computability.encodingList Bool) f →
        ∃ m : RelationalOracle.Machine,
        ∀ p : Polynomial ℕ, ∃ t : Polynomial ℕ,
        ∀ oracle : RelationalOracle.Word → RelationalOracle.Word,
          (∀ q i, (RelationalOracle.physicalEncoding G).decode q = some i →
            1 ≤ i.circuit.length → 0 < ‖i.amplitude‖ ^ 2 →
            (∃ z : ℚ, BitEncoding.rat.decode (oracle q) = some z ∧ 0 ≤ z ∧
              ‖i.amplitude‖ ^ e / (2 : ℝ) ^ ((i.circuit.length : ℝ) ^ (1 - ε)) ≤ (z : ℝ) ∧
              (z : ℝ) ≤ (2 : ℝ) ^ ((i.circuit.length : ℝ) ^ (1 - ε)) * ‖i.amplitude‖ ^ e) ∧
            (oracle q).length ≤ p.eval q.length) →
          ∀ x, ∃ steps cost qs,
            m.Run oracle (m.initial x) (m.final (BitEncoding.nat.encode (f x))) steps cost qs ∧
            cost ≤ t.eval x.length ∧ ∀ q a, (q, a) ∈ qs →
              ∃ i, (RelationalOracle.physicalEncoding G).decode q = some i ∧
                1 ≤ i.circuit.length ∧ 0 < ‖i.amplitude‖ ^ 2 := by
  exact Amplification.hard

theorem exact_probabilities_and_marginals :
    ∀ G : Library,
      ((∀ g, IsMonomial (G.matrix g)) ∨
        (∀ g, IsProductPreserving (G.matrix g)) ∨
        (∃ D : DiagonalUnaryFrame, ∀ g, IsClifford (D.conjugate (G.matrix g)))) →
      (∃ p : RelationalOracle.Instance G → G.fixedField,
        FP (RelationalOracle.circuitCodec G) G.fieldEncoding p ∧
        ∀ i, (p i : ℂ) = ((‖i.amplitude‖ ^ 2 : ℝ) : ℂ)) ∧
      (∃ p : RelationalOracle.Instance G × List ℕ → G.fixedField,
        FP ((RelationalOracle.circuitCodec G).prod BitEncoding.nat.list) G.fieldEncoding p ∧
        ∀ i S, (p (i, S) : ℂ) =
          ((∑ z : Bits i.width, if ∀ j : Fin i.width, j.val ∈ S → z j = i.output j
            then ‖i.circuit.amplitude i.input z‖ ^ 2 else 0 : ℝ) : ℂ)) := by
  exact fun G => (Paper.outputProbabilityDichotomy G).1

theorem unary_filter_criterion :
    ∀ G : Library,
      ¬ ((∀ g, IsMonomial (G.matrix g)) ∨
        (∀ g, IsProductPreserving (G.matrix g)) ∨
        (∃ D : DiagonalUnaryFrame, ∀ g, IsClifford (D.conjugate (G.matrix g)))) ↔
      ∃ T : Gadget G 1 1, T.matrix.det ≠ 0 ∧
        ¬ ∃ c : ℝ, 0 < c ∧
          T.matrix.conjTranspose * T.matrix = (c : ℂ) • (1 : QMatrix 1) := by
  exact Paper.unaryFilterCriterion

theorem growing_factor_oracles :
    ∀ (G : Library) (ε : ℝ), ε < 1 → ∀ e : ℕ, e = 1 ∨ e = 2 →
      ∃ (p : Polynomial ℕ) (oracle : RelationalOracle.Word → RelationalOracle.Word),
        ∀ q i, (RelationalOracle.physicalEncoding G).decode q = some i →
          1 ≤ i.circuit.length → 0 < ‖i.amplitude‖ ^ 2 →
          (∃ z : ℚ, BitEncoding.rat.decode (oracle q) = some z ∧ 0 ≤ z ∧
            ‖i.amplitude‖ ^ e / (2 : ℝ) ^ ((i.circuit.length : ℝ) ^ (1 - ε)) ≤ (z : ℝ) ∧
            (z : ℝ) ≤ (2 : ℝ) ^ ((i.circuit.length : ℝ) ^ (1 - ε)) * ‖i.amplitude‖ ^ e) ∧
          (oracle q).length ≤ p.eval q.length := by
  intro G ε hε e he
  obtain ⟨mag, prob⟩ := Paper.growingFactorOracles G ε hε
  rcases he with rfl | rfl
  · exact mag
  · exact prob

end AmplitudeNorm.PaperComparison
