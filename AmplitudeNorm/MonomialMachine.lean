import AmplitudeNorm.MonomialMachineSemantics
import AmplitudeNorm.MonomialMachineFinish
import AmplitudeNorm.MonomialMachineFold
import AmplitudeNorm.TargetStatement

/-!
# Exact polynomial-time simulation of monomial gate libraries

The machine reads the original framed binary circuit encoding, including its
explicit ordered wire lists and full boundary bit strings. It scans and updates
only one current bit vector. A fixed finite transition table emits one actual
library entry per physical gate. A second actual TM2 fold multiplies the entry
word using canonical rational coordinates in the fixed number field.

The runtime includes the variable-length scans, copying, framing, list folds,
endpoint comparison and field arithmetic. Every intermediate encoded length is
bounded by a proved polynomial. No unit-cost algebraic arithmetic, assumed
simulator, full `2^width` state vector, or extra input promise is introduced.
-/
noncomputable section
namespace AmplitudeNorm.MonomialMachine
open PlanarHom PlanarHom.Complexity
open PairProjectionMachines ArithmeticCircuitPrimitives RelationalOracle
open MonomialMachineTransition MonomialMachineSemantics

variable (G : Library) (hG : ∀ g, IsMonomial (G.matrix g))

/-- Executable list semantics on raw input. Width is already represented by the
full endpoints; no exponential allocation from its binary header is performed. -/
def evaluateRaw (r : RawInstance) : G.fixedField :=
  let final := r.2.1.foldl (step G hG) (r.2.2.1,[])
  if final.1 = r.2.2.2 then (final.2.map G.fieldEntry).prod else 0

/-- The variable circuit loop is compiled by the actual framed-list fold. -/
theorem fp_circuit_fold :
    FP ((stateEncoding G).prod rawGateCodec.list) (stateEncoding G)
      (fun p => p.2.foldl (step G hG) p.1) :=
  MonomialMachineFold.fp_fold G rawGateCodec (step G hG) (fp_step G hG)
    (fun s a => (step_lengths G hG s a).1)
    (fun s a => (step_lengths G hG s a).2)

/-- A genuine polynomial-time machine for raw circuit lists. Arbitrary malformed
raw data is harmless; correctness is needed on the faithfully encoded instances. -/
theorem fp_evaluateRaw : FP rawInstanceCodec G.fieldEncoding (evaluateRaw G hG) := by
  have hrest := fp_snd BitEncoding.nat
    (rawGateCodec.list.prod (BitEncoding.bool.list.prod BitEncoding.bool.list))
  have hg := hrest.comp (fp_fst rawGateCodec.list
    (BitEncoding.bool.list.prod BitEncoding.bool.list))
  have hends := hrest.comp (fp_snd rawGateCodec.list
    (BitEncoding.bool.list.prod BitEncoding.bool.list))
  have hx := hends.comp (fp_fst BitEncoding.bool.list BitEncoding.bool.list)
  have hy := hends.comp (fp_snd BitEncoding.bool.list BitEncoding.bool.list)
  have hinit := hx.pair (fp_const rawInstanceCodec G.entryEncoding.list [])
  have hrun := (hinit.pair hg).comp (fp_circuit_fold G hG)
  exact (hrun.pair hy).comp (MonomialMachineFinish.fp_finish G)

/-- Correctness for the original physical circuit, with no change of basis or
additional gates. Ordered placements and zero amplitudes are both preserved. -/
theorem evaluateRaw_instance (i : Instance G) :
    evaluateRaw G hG (instanceRaw i) = TargetStatement.exactValue i := by
  classical
  unfold evaluateRaw instanceRaw
  rw [fold_raw_physical]
  simp only [List.nil_append]
  rw [TargetStatement.exactValue,fieldEval_run G hG]
  simp only [List.ofFn_inj]
  split_ifs <;> simp_all

/-- First easy branch of the paper: an unconditional genuine TM2 FP theorem for
all literal monomial libraries, using the target's original binary encoding. -/
theorem exactAmplitudeFP (hG : ∀ g, IsMonomial (G.matrix g)) : TargetStatement.ExactAmplitudeFP G := by
  have hview : FP (circuitCodec G) rawInstanceCodec (instanceRaw (G := G)) :=
    fp_code_view _ _ _ (fun _ => rfl)
  exact (hview.comp (fp_evaluateRaw G hG)).congr (evaluateRaw_instance G hG)

end AmplitudeNorm.MonomialMachine
