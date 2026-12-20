import AmplitudeNorm.CountingOracleReduction
import AmplitudeNorm.CircuitTensorMachine
import AmplitudeNorm.DataFieldOracleDeamplification

/-! Complete proved adapter from a genuine physical normalized-query compiler
to the strict relational oracle-machine endpoint. The remaining compiler input
is an actual FP function and its amplitude error, not a simulation axiom. -/
namespace AmplitudeNorm.DataFieldCountingOracleReduction
open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines (fp_fst fp_snd)
open CountingRecovery ContextualCountingOracleReduction

noncomputable def amplified (G : Library) (t : ℕ) (query : State → RelationalOracle.Instance G)
    (s : State) : RelationalOracle.Instance G := CircuitTensorMachine.power (query s) t

noncomputable def post (F : AlgebraicDataField) (t : ℕ) (D : State → ℚ) (lam : State → F.fixedField)
    (p : State × ℚ) : ℚ := DataFieldOracleDeamplification.fieldPostprocess F t (D p.1,p.2,lam p.1)

theorem fp_amplified (G : Library) (t : ℕ) (query : State → RelationalOracle.Instance G)
    (hq : FP stateCodec (RelationalOracle.circuitCodec G) query) :
    FP stateCodec (RelationalOracle.circuitCodec G) (amplified G t query) :=
  hq.comp (CircuitTensorMachine.fp_power G t)

theorem fp_post (F : AlgebraicDataField) (t : ℕ) (D : State → ℚ) (lam : State → F.fixedField)
    (hD : FP stateCodec BitEncoding.rat D) (hlam : FP stateCodec F.fieldEncoding lam) :
    FP (stateCodec.prod BitEncoding.rat) BitEncoding.rat (post F t D lam) := by
  have hs := fp_fst stateCodec BitEncoding.rat
  have ha := fp_snd stateCodec BitEncoding.rat
  exact ((hs.comp hD).pair (ha.pair (hs.comp hlam))).comp (DataFieldOracleDeamplification.fp_fieldPostprocess F t)

/-- The physical compiler's error guarantee supplies nonzero queries and all
numeric accuracy requirements. The returned machine has correct quantifier
order, arbitrary valid rational answer encodings, and unrestricted zeros. -/
theorem computes (G : Library) (F : AlgebraicDataField) (K : ℝ) (hK : 1 < K)
    (f : Complexity.CountingFunction) (clock : Polynomial ℕ)
    (bound : ∀x,f x ≤ (2:ℕ)^(clock.eval x.length))
    (query : State → RelationalOracle.Instance G) (D : State → ℚ) (lam : State → F.fixedField)
    (hq : FP stateCodec (RelationalOracle.circuitCodec G) query)
    (hD : FP stateCodec BitEncoding.rat D) (hlam : FP stateCodec F.fieldEncoding lam)
    (correct : ∀x I,Contains (f x) (2^(clock.eval x.length)) I → I.1 < I.2 →
      0 ≤ D (x,I) ∧ lam (x,I) ≠ 0 ∧
      |(D (x,I) : ℝ)*‖(query (x,I)).amplitude‖/‖(lam (x,I) : ℂ)‖ -
        (((f x : ℤ)-shift I : ℤ) : ℝ)| ≤ 1/64) :
    ∃machine : RelationalOracle.Machine,
      RelationalOracle.ComputesUnrestrictedZero (RelationalOracle.physicalEncoding G) K machine
        (fun x => BitEncoding.nat.encode (f x)) := by
  obtain ⟨t,ht,hamp⟩ := OracleDeamplification.exists_degree K hK
  have hqa := fp_amplified G t query hq
  have hpost := fp_post F t D lam hD hlam
  have nonzero : ∀x I,Contains (f x) (2^(clock.eval x.length)) I → I.1 < I.2 →
      (query (x,I)).amplitude ≠ 0 := by
    intro x I hI hlt
    apply OracleDeamplification.amplitude_ne_zero_of_error
      (D (x,I)) ‖(lam (x,I) : ℂ)‖ (((f x : ℤ)-shift I : ℤ) : ℝ)
    · exact_mod_cast (query_safe hI hlt).2.2
    · exact (correct x I hI hlt).2.2
  refine ⟨CountingOracleReduction.machine G clock (amplified G t query) (post F t D lam) hqa hpost,
    CountingOracleReduction.computes_unrestrictedZero G K f clock bound (amplified G t query)
      (post F t D lam) hqa hpost ?_ ?_⟩
  · intro x I hI hlt
    dsimp only [amplified]
    rw [CircuitTensorMachine.power_amplitude]
    exact pow_ne_zero t (nonzero x I hI hlt)
  · intro x I z hI hlt hz
    obtain ⟨hDpos,hlam0,herror⟩ := correct x I hI hlt
    have hpower : ‖(amplified G t query (x,I)).amplitude‖ = ‖(query (x,I)).amplitude‖^t := by
      simp [amplified,CircuitTensorMachine.power_amplitude,norm_pow]
    have hf := DataFieldOracleDeamplification.fieldPostprocess_factor_of_normApprox F t ht
      (D (x,I)) z hDpos (lam (x,I)) hlam0 (query (x,I)).amplitude
      (amplified G t query (x,I)).amplitude (nonzero x I hI hlt) hpower K
      (lt_trans (by norm_num) hK) hamp hz
    refine ⟨OracleDeamplification.rationalWitness (((f x : ℤ)-shift I : ℤ) : ℚ)
      (post F t D lam ((x,I),z)),?_⟩
    apply OracleDeamplification.rationalWitness_spec _ _
      ((D (x,I) : ℝ)*‖(query (x,I)).amplitude‖/‖(lam (x,I) : ℂ)‖)
    · simpa only [Rat.cast_intCast] using herror
    · exact hf.2.2.1
    · exact hf.2.2.2

end AmplitudeNorm.DataFieldCountingOracleReduction
