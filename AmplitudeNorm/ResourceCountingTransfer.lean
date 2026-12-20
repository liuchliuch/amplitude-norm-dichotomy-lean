import AmplitudeNorm.ResourceCountingTransferArithmetic
import AmplitudeNorm.ResourceNetworkScalar
import AmplitudeNorm.ResourceSimulationGlobal

/-! Conditional physical counting hardness from the actually supplied finite
family of dyadic primitive compilers. The query, its precision, and its exact
normalization all have proved finite-machine polynomial-time implementations.

The structural argument supplies the primitive compilers for libraries
outside the three tractable classes. The common algebraic data field adds
no gates to the physical library. -/
noncomputable section
namespace AmplitudeNorm.ResourceCountingTransfer
open PlanarHom Complexity SingleTapeNondeterministic
open CountingRecovery ContextualCountingOracleReduction
open ResourceSimulationGlobal (Compilers)

variable {G : Library} (C : Compilers G)

/-- Both code generation and scalar evaluation use this same literal depth. -/
def localDepth (M : PolynomialMachine) (s : State) : ℕ :=
  ResourceSimulationGlobal.depth (precision M s) (reference M s)

def physicalQuery (M : PolynomialMachine) (s : State) : RelationalOracle.Instance G :=
  ResourceSimulationGlobal.scheduledQuery C (precision M s,reference M s)

def scalar (M : PolynomialMachine) (s : State) : (ResourceNetworkScalar.sharedField C).fixedField :=
  ResourceNetworkScalar.totalValue C (localDepth M s) (reference M s)

theorem fp_localDepth (M : PolynomialMachine) : FP stateCodec BitEncoding.unaryNat (localDepth M) :=
  ((fp_precision M).pair (fp_reference M)).comp ResourceSimulationGlobal.fp_depth

theorem fp_physicalQuery (M : PolynomialMachine) :
    FP stateCodec (RelationalOracle.circuitCodec G) (physicalQuery C M) :=
  ((fp_precision M).pair (fp_reference M)).comp (ResourceSimulationGlobal.fp_scheduledQuery C)

theorem fp_scalar (M : PolynomialMachine) :
    FP stateCodec (ResourceNetworkScalar.sharedField C).fieldEncoding (scalar C M) :=
  ((fp_localDepth M).pair (fp_reference M)).comp (ResourceNetworkScalar.fp_totalValue C)

theorem scalar_ne_zero (M : PolynomialMachine) (s : State) : scalar C M s ≠ 0 :=
  ResourceNetworkScalar.totalValue_ne_zero C _ _

theorem scalar_coe (M : PolynomialMachine) (s : State) :
    (scalar C M s : ℂ)=ResourceSimulationGlobal.totalScalar C (localDepth M s) (reference M s).circuit :=
  ResourceNetworkScalar.totalValue_coe C _ _

/-- The scalar is the normalization of this actual emitted physical query,
not the normalization of a separate existentially chosen gadget. -/
theorem physicalQuery_error (M : PolynomialMachine) (s : State) :
    ‖(scalar C M s : ℂ)⁻¹*(physicalQuery C M s).amplitude-(reference M s).amplitude‖≤
      (1/2:ℝ)^(precision M s) := by
  rw [scalar_coe]
  exact ResourceSimulationGlobal.query_error C _ _

theorem query_correct (M : PolynomialMachine) (x : List Bool) (I : Interval)
    (hI : Contains (M.count x) (2^(M.time.eval x.length)) I) (hlt : I.1<I.2) :
    0≤denominator M (x,I) ∧ scalar C M (x,I)≠0 ∧
      |(denominator M (x,I) : ℝ)*‖(physicalQuery C M (x,I)).amplitude‖/‖(scalar C M (x,I) : ℂ)‖-
        (((M.count x : ℤ)-shift I : ℤ) : ℝ)|≤1/64 :=
  ⟨(denominator_pos M (x,I)).le,scalar_ne_zero C M (x,I),
    count_error_of_amplitude_error M x I hI hlt _ _ (physicalQuery_error C M (x,I))⟩

/-- Nonzero holds on every interval on which the actual adaptive machine asks
a question. The relation is still completely unrestricted at physical zero. -/
theorem physicalQuery_nonzero (M : PolynomialMachine) (x : List Bool) (I : Interval)
    (hI : Contains (M.count x) (2^(M.time.eval x.length)) I) (hlt : I.1<I.2) :
    (physicalQuery C M (x,I)).amplitude ≠ 0 := by
  apply OracleDeamplification.amplitude_ne_zero_of_error
    (denominator M (x,I)) ‖(scalar C M (x,I) : ℂ)‖ (((M.count x : ℤ)-shift I : ℤ) : ℝ)
  · exact_mod_cast (query_safe hI hlt).2.2
  · exact (query_correct C M x I hI hlt).2.2

/-- An actual strict OracleTM2 computes the count for every allowed rational
answer encoding. All communication and query compilation costs are charged. -/
theorem computes (C : Compilers G) (M : PolynomialMachine) (K : ℝ) (hK : 1<K) :
    ∃ machine : RelationalOracle.Machine,
      RelationalOracle.ComputesUnrestrictedZero (RelationalOracle.physicalEncoding G) K machine
        (fun x => BitEncoding.nat.encode (M.count x)) :=
  DataFieldCountingOracleReduction.computes G (ResourceNetworkScalar.sharedField C) K hK
    M.count M.time (CountingReferenceOracleReduction.count_bound M)
    (physicalQuery C M) (denominator M) (scalar C M) (fp_physicalQuery C M)
    (fp_denominator M) (fp_scalar C M) (query_correct C M)

/-- Genuine hardness for the original physical library, conditional only on
the given six actual local dyadic resource compilers. Structural resource
existence is intentionally not asserted here. -/
theorem sharpP_hard (C : Compilers G) (K : ℝ) (hK : 1<K) : TargetStatement.NormRelationSharpPHard G K := by
  intro f hf
  obtain ⟨M,hM⟩ := (Counting.Bridge.CountingCookLevin.bits_inSharpP_iff_singleTapeSharpP f).mp hf
  have hcount : f=M.count := funext hM
  rw [hcount]
  exact computes C M K hK

end AmplitudeNorm.ResourceCountingTransfer
