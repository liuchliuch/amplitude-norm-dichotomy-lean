import AmplitudeNorm.CountingUpdateMachine
import PlanarHom.NonadaptiveReductionCompiler
import PlanarHom.ListMutationMachines

namespace AmplitudeNorm.CountingRoundMachine
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open AmplitudeNorm.CountingRecovery AmplitudeNorm.CountingRecoveryMachine
open AmplitudeNorm.CountingUpdateMachine

 def prepare (I : Interval) : Interval × List Interval :=
  (I, if I.1 < I.2 then [I] else [])

def finish (p : Interval × List ℚ) : Interval :=
  if p.1.1 < p.1.2 then update p.1 (p.2.headD 0) else p.1

theorem fp_prepare : FP intervalCodec (intervalCodec.prod intervalCodec.list) prepare := by
  have one := ((fp_id intervalCodec).pair (fp_const intervalCodec intervalCodec.list [])).comp
    (PlanarHom.ListMutationMachines.fp_cons intervalCodec)
  exact (fp_id intervalCodec).pair
    (fp_lt.ite one (fp_const intervalCodec intervalCodec.list []))

theorem fp_finish : FP (intervalCodec.prod BitEncoding.rat.list) intervalCodec finish := by
  have old := fp_fst intervalCodec BitEncoding.rat.list
  exact (old.comp fp_lt).ite fp_answer_update old

def source (estimate : Interval → ℚ) : PromiseProblem where
  valid q := ∃ I, intervalCodec.encode I = q
  value := estimateOracle estimate

def target (estimate : Interval → ℚ) : PromiseProblem where
  valid q := ∃ I, intervalCodec.encode I = q
  value := fun q => intervalCodec.encode (step estimate ((intervalCodec.decode q).getD (0,0)))

/-- Real query plus real local update, including a zero-query singleton branch.
Its intermediate oracle returns only rational estimates. It does not compute
updated intervals on the caller's behalf. -/
noncomputable def reduction (estimate : Interval → ℚ) (answerBound : Polynomial ℕ)
    (bound : ∀ I, (BitEncoding.rat.encode (estimate I)).length ≤
      answerBound.eval (intervalCodec.encode I).length) :
    PromisePolyTimeTuringReduction (target estimate) (source estimate) :=
  nonadaptiveReduction intervalCodec intervalCodec intervalCodec BitEncoding.rat intervalCodec
    (target estimate) (source estimate) prepare estimate finish
    (Classical.choice fp_prepare) (Classical.choice fp_finish)
    (fun raw _ => (intervalCodec.decode raw).getD (0,0))
    (by rintro raw ⟨I, rfl⟩; simp [intervalCodec.decode_encode])
    (by intro raw h q hq; exact ⟨q, rfl⟩)
    (by intro q hq; simp [source, estimateOracle, PlanarHom.ListMapMachines.typedOracle_encode])
    (by
      rintro raw ⟨I, rfl⟩
      simp only [intervalCodec.decode_encode, Option.getD_some]
      by_cases h : I.1 < I.2 <;>
        simp [prepare, finish, target, step, h, intervalCodec.decode_encode])
    answerBound
    (by
      rintro q ⟨I, rfl⟩
      simpa [source, estimateOracle, PlanarHom.ListMapMachines.typedOracle_encode] using bound I)

end AmplitudeNorm.CountingRoundMachine
