import AmplitudeNorm.CountingRoundMachine
import PlanarHom.BoundedIterationMachine
import PlanarHom.EncodingSizeBounds

namespace AmplitudeNorm.CountingAdaptiveMachine
open PlanarHom.Complexity
open AmplitudeNorm.CountingRecovery AmplitudeNorm.CountingRecoveryMachine

 theorem recover_eq_iterate (estimate : Interval → ℚ) (t : ℕ) (I : Interval) :
    recover estimate t I = (step estimate)^[t] I := by
  induction t generalizing I with
  | zero => rfl
  | succ t ih => simpa [recover, Function.iterate_succ_apply] using ih (step estimate I)

theorem interval_size (n : ℕ) (N : ℤ) (I : Interval) (h : Contains N (2^n) I) :
    (intervalCodec.encode I).length ≤ 6*n+13 := by
  obtain ⟨h0, hl, hu, hB⟩ := h
  have hu0 : 0 ≤ I.2 := le_trans h0 (le_trans hl hu)
  have hlB : I.1 ≤ (2:ℤ)^n := hl.trans (hu.trans hB)
  have ha : I.1.natAbs ≤ (2:ℕ)^n := by
    exact_mod_cast (show (I.1.natAbs : ℤ) ≤ (2:ℤ)^n by simpa [Int.natCast_natAbs, abs_of_nonneg h0] using hlB)
  have hb : I.2.natAbs ≤ (2:ℕ)^n := by
    exact_mod_cast (show (I.2.natAbs : ℤ) ≤ (2:ℤ)^n by simpa [Int.natCast_natAbs, abs_of_nonneg hu0] using hB)
  have hla := PlanarHom.EncodingSizeBounds.int_encoding_length_le_of_natAbs_le_pow ha
  have hlb := PlanarHom.EncodingSizeBounds.int_encoding_length_le_of_natAbs_le_pow hb
  have hs : Nat.size 2 = 2 := rfl
  rw [hs] at hla hlb
  simp only [intervalCodec, BitEncoding.prod_length]
  omega

noncomputable def machine (estimate : Interval → ℚ) (p : Polynomial ℕ)
    (bound : ∀ I, (BitEncoding.rat.encode (estimate I)).length ≤ p.eval (intervalCodec.encode I).length) :
    OracleTM2 := PlanarHom.OracleReductionComposition.composeMachine
      PlanarHom.BoundedIterationMachine.machine (CountingRoundMachine.reduction estimate p bound).machine

/-- Complete adaptive numeric recovery with real local update machines substituted
into the finite-control iteration wrapper. The explicit cost is polynomial in
n and the literal input length for every fixed answer-size budget. -/
theorem run (estimate : Interval → ℚ) (p : Polynomial ℕ)
    (bound : ∀ I, (BitEncoding.rat.encode (estimate I)).length ≤ p.eval (intervalCodec.encode I).length)
    (n : ℕ) (N : ℤ) (h0 : 0 ≤ N) (hN : N ≤ (2:ℤ)^n)
    (law : EstimateLaw N (2^n) estimate) :
    let input := (BitEncoding.unaryNat.prod intervalCodec).encode (n+1, (0, (2:ℤ)^n))
    let C := (n+1)*(2*(6*n+13)+3)+2
    let r := CountingRoundMachine.reduction estimate p bound
    ∃ s t qs, (machine estimate p bound).Run (estimateOracle estimate)
      ((machine estimate p bound).initial input)
      ((machine estimate p bound).final (intervalCodec.encode (N,N))) s t qs ∧
      t ≤ C * (6 + input.length +
        (PlanarHom.MachineComposition.machinePushBound PlanarHom.BoundedIterationMachine.machine.core.tm + 5)*C + r.time.eval C) ∧
      ∀ q a, (q,a) ∈ qs → (CountingRoundMachine.source estimate).valid q := by
  dsimp only
  let outer := PlanarHom.BoundedIterationMachine.machine
  let r := CountingRoundMachine.reduction estimate p bound
  let input := (BitEncoding.unaryNat.prod intervalCodec).encode (n+1, (0, (2:ℤ)^n))
  let C := (n+1)*(2*(6*n+13)+3)+2
  have hi : Contains N (2^n) (0,(2:ℤ)^n) := ⟨le_rfl,h0,hN,le_rfl⟩
  have size : ∀ i, i ≤ n+1 →
      (intervalCodec.encode ((step estimate)^[i] (0,(2:ℤ)^n))).length ≤ 6*n+13 := by
    intro i _
    apply interval_size n N
    rw [← recover_eq_iterate]
    exact recover_contains law i _ hi
  obtain ⟨s,t,qs,hr,ht,hgood⟩ := PlanarHom.BoundedIterationMachine.run
    (e := intervalCodec) (f := step estimate) (n+1) (0,(2:ℤ)^n) (6*n+13) size
  have outputs : ∀ q, (CountingRoundMachine.target estimate).valid q → ∃ s t qs,
      r.machine.Run (estimateOracle estimate) (r.machine.initial q)
        (r.machine.final (PlanarHom.BoundedIterationMachine.typedOracle intervalCodec (step estimate) q)) s t qs ∧
      t ≤ r.time.eval q.length ∧ ∀ q a, (q,a) ∈ qs → (CountingRoundMachine.source estimate).valid q := by
    intro q hq
    obtain ⟨J,rfl⟩ := hq
    simpa [CountingRoundMachine.target, PlanarHom.BoundedIterationMachine.typedOracle_encode,
      intervalCodec.decode_encode] using r.computes (estimateOracle estimate) (by intro q hq; rfl)
        (intervalCodec.encode J) ⟨J,rfl⟩
  obtain ⟨s',t',qs',hr',ht',hg'⟩ := PlanarHom.OracleReductionComposition.replace_run
    outer r.machine (estimateOracle estimate) r.time
    (CountingRoundMachine.target estimate).valid (CountingRoundMachine.source estimate).valid
    outputs hr input.length (PlanarHom.OracleReductionComposition.initial_length outer input)
    (by intro q a hqa; obtain ⟨J,hJ⟩ := hgood (q,a) hqa; exact ⟨J, (congrArg Prod.fst hJ).symm⟩)
  rw [PlanarHom.OracleReductionComposition.initial_eq,
    PlanarHom.OracleReductionComposition.final_eq] at hr'
  have hfinal : (step estimate)^[n+1] (0,(2:ℤ)^n) = (N,N) := by
    rw [← recover_eq_iterate]
    exact recover_count n N estimate h0 hN law
  rw [hfinal] at hr'
  refine ⟨s',t',qs',hr',?_,hg'⟩
  apply ht'.trans
  apply Nat.mul_le_mul ht
  have hp := PlanarHom.MachineComposition.natPolynomial_monotone r.time ht
  dsimp [C] at *
  nlinarith

open Polynomial

noncomputable def outerTime : Polynomial ℕ :=
  X * (C 2 * (C 6 * X + C 13) + C 3) + C 2

noncomputable def time (estimate : Interval → ℚ) (p : Polynomial ℕ)
    (bound : ∀ I, (BitEncoding.rat.encode (estimate I)).length ≤ p.eval (intervalCodec.encode I).length) :
    Polynomial ℕ := PlanarHom.OracleSubstitution.timePolynomial
      PlanarHom.BoundedIterationMachine.machine outerTime
      (CountingRoundMachine.reduction estimate p bound).time

/-- The charged bound is polynomial in the literal binary/unary input word,
not in the exponentially large count. -/
theorem run_polynomial (estimate : Interval → ℚ) (p : Polynomial ℕ)
    (bound : ∀ I, (BitEncoding.rat.encode (estimate I)).length ≤ p.eval (intervalCodec.encode I).length)
    (n : ℕ) (N : ℤ) (h0 : 0 ≤ N) (hN : N ≤ (2:ℤ)^n)
    (law : EstimateLaw N (2^n) estimate) :
    let input := (BitEncoding.unaryNat.prod intervalCodec).encode (n+1, (0, (2:ℤ)^n))
    ∃ s t qs, (machine estimate p bound).Run (estimateOracle estimate)
      ((machine estimate p bound).initial input)
      ((machine estimate p bound).final (intervalCodec.encode (N,N))) s t qs ∧
      t ≤ (time estimate p bound).eval input.length ∧
      ∀ q a, (q,a) ∈ qs → (CountingRoundMachine.source estimate).valid q := by
  dsimp only
  let input := (BitEncoding.unaryNat.prod intervalCodec).encode (n+1, (0, (2:ℤ)^n))
  obtain ⟨s,t,qs,hr,ht,hg⟩ := run estimate p bound n N h0 hN law
  refine ⟨s,t,qs,hr,ht.trans ?_,hg⟩
  apply PlanarHom.OracleReductionComposition.bound_polynomial
    PlanarHom.BoundedIterationMachine.machine outerTime
  have hn : n+1 ≤ input.length := by
    simp only [input, BitEncoding.prod_length, BitEncoding.unaryNat_length]
    omega
  simp only [outerTime, eval_add, eval_mul, eval_C, eval_X]
  change (n+1)*(2*(6*n+13)+3)+2 ≤ input.length*(2*(6*input.length+13)+3)+2
  nlinarith

/-- The compiled program is independent of the estimate function and its budget.
Those parameters are used in semantics and bounds, not as advice in the code. -/
theorem machine_independent (f g : Interval → ℚ) (p q : Polynomial ℕ)
    (hf : ∀ I, (BitEncoding.rat.encode (f I)).length ≤ p.eval (intervalCodec.encode I).length)
    (hg : ∀ I, (BitEncoding.rat.encode (g I)).length ≤ q.eval (intervalCodec.encode I).length) :
    machine f p hf = machine g q hg := by rfl

/-- For a shared answer budget, even the runtime polynomial is shared. -/
theorem time_independent (f g : Interval → ℚ) (p : Polynomial ℕ)
    (hf : ∀ I, (BitEncoding.rat.encode (f I)).length ≤ p.eval (intervalCodec.encode I).length)
    (hg : ∀ I, (BitEncoding.rat.encode (g I)).length ≤ p.eval (intervalCodec.encode I).length) :
    time f p hf = time g p hg := by rfl

end AmplitudeNorm.CountingAdaptiveMachine
