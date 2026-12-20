import AmplitudeNorm.CircuitNormalizer
import AmplitudeNorm.VariablePower

/-!
# Amplification of physical queries

A fixed polynomial in the original gate count specifies the number of
disjoint copies. The final block is a fixed circuit, which can ensure the
query has positive length even when the original circuit is empty.
-/
namespace AmplitudeNorm.Amplification
open PlanarHom Complexity RelationalOracle CircuitTensorMachine

def amplified {G : Library} (pad : Instance G) (d : ℕ) (i : Instance G) : Instance G :=
  parallel (power i (copies d i.circuit.length)) pad

theorem amplified_length {G : Library} (pad : Instance G) (d : ℕ) (i : Instance G) :
    (amplified pad d i).circuit.length =
      i.circuit.length * copies d i.circuit.length + pad.circuit.length := by
  simp only [amplified, parallel, CircuitTensor.parallel_length, power_length]

theorem amplified_amplitude {G : Library} (pad : Instance G) (d : ℕ) (i : Instance G) :
    (amplified pad d i).amplitude =
      i.amplitude ^ copies d i.circuit.length * pad.amplitude := by
  simp only [amplified, parallel_amplitude, power_amplitude]

private theorem fp_appendPad {G : Library} (pad : Instance G) :
    FP (circuitCodec G) (circuitCodec G) (fun i => parallel i pad) := by
  have raw : FP (circuitCodec G) rawInstanceCodec instanceRaw :=
    fp_code_view _ _ _ (fun _ => rfl)
  have fixed := fp_const (circuitCodec G) rawInstanceCodec (instanceRaw pad)
  exact ((raw.pair fixed).comp fp_parallelRaw).transportOutput
    (fun i => congrArg rawInstanceCodec.encode (parallel_raw i pad).symm)

/-- One finite machine handles every valid word, including noncanonical
encodings. It outputs the copy count in unary and the amplified circuit. -/
theorem fp_amplified (G : Library) (pad : Instance G) (d : ℕ) :
    FP (BitEncoding.ValidWord.encoding (circuitCodec G))
      (BitEncoding.unaryNat.prod (circuitCodec G))
      (fun w => (copies d w.value.circuit.length, amplified pad d w.value)) := by
  have original := fp_normalizeCircuit G
  have count := (original.comp (fp_circuitLength G)).comp (fp_copies d)
  have tensor := (original.pair count).comp (fp_variablePower G)
  exact count.pair (tensor.comp (fp_appendPad pad))

end AmplitudeNorm.Amplification
