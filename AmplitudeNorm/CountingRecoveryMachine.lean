import AmplitudeNorm.CountingRecovery
import PlanarHom.ContextualOracleBatch

/-! Genuine query stage only. The answer is a rational estimate, not an updated
interval. The old interval is retained verbatim for subsequent local arithmetic.
No physical amplitude compiler or adaptive update machine is asserted here. -/
namespace AmplitudeNorm.CountingRecoveryMachine
open PlanarHom.Complexity Polynomial
open AmplitudeNorm.CountingRecovery

def intervalCodec : BitEncoding Interval := BitEncoding.int.prod BitEncoding.int

def queryInput (I : Interval) : Bits :=
  BitEncoding.frame (intervalCodec.encode I) ++ intervalCodec.list.encode [I]

def queryOutput (I : Interval) (r : ℚ) : Bits :=
  BitEncoding.frame (intervalCodec.encode I) ++ BitEncoding.rat.list.encode [r]

def estimateOracle (estimate : Interval → ℚ) : Bits → Bits :=
  PlanarHom.ListMapMachines.typedOracle intervalCodec BitEncoding.rat estimate

def queryMachine : OracleTM2 := PlanarHom.ContextualOracleBatch.machine

noncomputable def queryTime (answerBound : Polynomial ℕ) : Polynomial ℕ :=
  (C 4 * X + C 4) * (X + answerBound + C 4) + C 3 * X + C 4

/-- Actual finite-control run with retained context and full answer charging.
The bound depends explicitly on the estimate oracle's answer-size convention. -/
theorem query_run (estimate : Interval → ℚ) (answerBound : Polynomial ℕ)
    (bound : ∀ I, (BitEncoding.rat.encode (estimate I)).length ≤
      answerBound.eval (intervalCodec.encode I).length) (I : Interval) :
    ∃ steps cost qs,
      queryMachine.Run (estimateOracle estimate) (queryMachine.initial (queryInput I))
        (queryMachine.final (queryOutput I (estimate I))) steps cost qs ∧
      cost ≤ (queryTime answerBound).eval (queryInput I).length ∧
      ∀ qa ∈ qs, ∃ J : Interval,
        qa = (intervalCodec.encode J, BitEncoding.rat.encode (estimate J)) := by
  obtain ⟨s, t, qs, hr, ht, hgood⟩ :=
    PlanarHom.ListMapMachines.run (ea := intervalCodec) (eb := BitEncoding.rat)
      (f := estimate) [I]
  have hw := PlanarHom.ContextualOracleBatch.run (intervalCodec.encode I)
    (intervalCodec.list.encode [I]) (BitEncoding.rat.list.encode ([I].map estimate)) hr
  have hp := PlanarHom.ListMapMachines.mapTime_bound_of_output_bound
    intervalCodec BitEncoding.rat estimate answerBound bound [I]
  have hlen : (intervalCodec.list.encode [I]).length ≤ (queryInput I).length := by
    simp [queryInput]
  have hc : (intervalCodec.encode I).length ≤ (queryInput I).length := by
    simp [queryInput, BitEncoding.frame_length]
    omega
  have hp' := hp.trans (PlanarHom.MachineComposition.natPolynomial_monotone
    ((C 4 * X + C 4) * (X + answerBound + C 4)) hlen)
  refine ⟨(intervalCodec.encode I).length + 1 + s + ((BitEncoding.frame (intervalCodec.encode I)).length + 2),
    (intervalCodec.encode I).length + 1 + t + ((BitEncoding.frame (intervalCodec.encode I)).length + 2), qs, ?_, ?_, hgood⟩
  · simpa [queryMachine, estimateOracle, queryInput, queryOutput] using hw
  · simp only [queryTime, eval_add, eval_mul, eval_C, eval_X,
      BitEncoding.frame_length] at *
    omega

end AmplitudeNorm.CountingRecoveryMachine
