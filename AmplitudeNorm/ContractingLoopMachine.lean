import AmplitudeNorm.ContractingStepMachine
import PlanarHom.ListMutationMachines
import PlanarHom.ListReverseMachines
import PlanarHom.RestrictedIterationMachine

/-! Actual compiler loop body with its output word serialized on tape.
A reachable-state height bound is required by the bounded-iteration compiler;
this file does not replace that bound with an unproved FP assumption. -/
noncomputable section
namespace AmplitudeNorm.ContractingLoopMachine
open PlanarHom Complexity ArithmeticCircuitPrimitives PairProjectionMachines
open ContractingStepMachine
variable (F : AlgebraicDataField) {n t : ℕ}

abbrev loopEncoding := BitEncoding.nat.list.prod (ContractingStepMachine.stateEncoding F (n := n))

def body (centers : Fin t → State F (n := n))
    (inverse : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField)
    (threshold : ℚ) (fallback : Fin t) (s : List ℕ × State F (n := n)) : List ℕ × State F (n := n) :=
  let out := step F centers inverse threshold fallback (List.finRange t) s.2
  (out.1 :: s.1, out.2)

theorem fp_body (centers : Fin t → State F (n := n))
    (inverse : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField)
    (threshold : ℚ) (fallback : Fin t) :
    FP (loopEncoding F) (loopEncoding F) (body F centers inverse threshold fallback) := by
  have hstep := (fp_snd BitEncoding.nat.list (stateEncoding F)).comp
    (fp_step F centers inverse threshold fallback (List.finRange t))
  have hindex := hstep.comp (fp_fst BitEncoding.nat (stateEncoding F))
  have hstate := hstep.comp (fp_snd BitEncoding.nat (stateEncoding F))
  have hlist := (hindex.pair (fp_fst BitEncoding.nat.list (stateEncoding F))).comp
    (ListMutationMachines.fp_cons BitEncoding.nat)
  exact hlist.pair hstate

theorem iterate_word_length (centers : Fin t → State F (n := n))
    (inverse : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField)
    (threshold : ℚ) (fallback : Fin t) (x : State F) (k : ℕ) :
    ((body F centers inverse threshold fallback)^[k] ([], x)).1.length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [Function.iterate_succ_apply', body] using congrArg Nat.succ ih

/-- Output reversal is itself implemented by an actual framed-list machine. -/
theorem fp_finish : FP (loopEncoding F (n := n)) BitEncoding.nat.list
    (fun s => s.1.reverse) :=
  (fp_fst BitEncoding.nat.list (stateEncoding F)).comp (ListReverseMachines.fp_reverse BitEncoding.nat)

end AmplitudeNorm.ContractingLoopMachine
