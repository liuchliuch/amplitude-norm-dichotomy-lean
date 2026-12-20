import AmplitudeNorm.ContextualCountingInitialization
import AmplitudeNorm.TargetStatement

/-! Proved reusable physical-oracle adapter. The hypotheses below ask for actual
FP query and postprocessing compilers and their scalar mathematical guarantees;
they do not assume a simulation, a reduction, or oracle-machine correctness. -/
set_option backward.isDefEq.respectTransparency false

namespace AmplitudeNorm.CountingOracleReduction
open PlanarHom.Complexity PlanarHom.MachineComposition Turing Polynomial
open CountingRecovery ContextualCountingOracleReduction

noncomputable def initialization (clock : Polynomial ℕ) :=
  PlanarHom.FiniteReachableAlphabetMachines.restrictComputer
    (Classical.choice (ContextualCountingInitialization.fp_initialData clock))

noncomputable def extraction :=
  PlanarHom.FiniteReachableAlphabetMachines.restrictComputer
    (Classical.choice ContextualCountingInitialization.fp_extract)

noncomputable def machine (G : Library) (clock : Polynomial ℕ)
    (query : State → RelationalOracle.Instance G) (post : State × ℚ → ℚ)
    (hq : FP stateCodec (RelationalOracle.circuitCodec G) query)
    (hp : FP (stateCodec.prod BitEncoding.rat) BitEncoding.rat post) : OracleTM2 := by
  let pre := initialization clock
  let out := extraction
  letI : ∀k,Fintype (pre.tm.Γ k) := PlanarHom.FiniteReachableAlphabetMachines.alphabetFintype
    (Classical.choice (ContextualCountingInitialization.fp_initialData clock))
  letI : ∀k,Fintype (out.tm.Γ k) := PlanarHom.FiniteReachableAlphabetMachines.alphabetFintype
    (Classical.choice ContextualCountingInitialization.fp_extract)
  exact PlanarHom.OraclePostcomposition.machine
    (PlanarHom.OraclePrecomposition.machine pre.toTM2ComputableAux
      (ContextualCountingOracleReduction.machine G query post hq hp)) out.toTM2ComputableAux

noncomputable def time (G : Library) (clock : Polynomial ℕ)
    (query : State → RelationalOracle.Instance G) (post : State × ℚ → ℚ)
    (hq : FP stateCodec (RelationalOracle.circuitCodec G) query)
    (hp : FP (stateCodec.prod BitEncoding.rat) BitEncoding.rat post) (p : Polynomial ℕ) : Polynomial ℕ :=
  let pre := initialization clock
  pre.time + (ContextualCountingOracleReduction.time G query post hq hp p).comp (outputLengthPolynomial pre) +
    extraction.time.comp (C 2*X + C 6*clock + C 14)

/-- One finite machine works for every raw original input and every oracle answer
budget. Runtime polynomials are chosen before the actual oracle or input. -/
theorem computes (G : Library) (K : ℝ) (f : Complexity.CountingFunction) (clock : Polynomial ℕ)
    (bound : ∀x, f x ≤ (2:ℕ)^(clock.eval x.length))
    (query : State → RelationalOracle.Instance G) (post : State × ℚ → ℚ)
    (hq : FP stateCodec (RelationalOracle.circuitCodec G) query)
    (hp : FP (stateCodec.prod BitEncoding.rat) BitEncoding.rat post)
    (safe : ∀x I,Contains (f x) (2^(clock.eval x.length)) I → I.1 < I.2 →
      (query (x,I)).amplitude ≠ 0)
    (accurate : ∀x I z,Contains (f x) (2^(clock.eval x.length)) I → I.1 < I.2 →
      NormApprox K (query (x,I)).amplitude z → ∃w : ℚ,
        |w - (((f x : ℤ) - shift I : ℤ) : ℚ)| ≤ 1/64 ∧
        post ((x,I),z)/(17/16) ≤ w ∧ w ≤ (17/16)*post ((x,I),z)) :
    RelationalOracle.Computes (RelationalOracle.physicalEncoding G) K
      (machine G clock query post hq hp) (fun x => BitEncoding.nat.encode (f x)) := by
  intro p
  refine ⟨time G clock query post hq hp p,?_⟩
  intro oracle ho x
  let pre := initialization clock
  let out := extraction
  let inner := ContextualCountingOracleReduction.machine G query post hq hp
  letI : ∀k,Fintype (pre.tm.Γ k) := PlanarHom.FiniteReachableAlphabetMachines.alphabetFintype
    (Classical.choice (ContextualCountingInitialization.fp_initialData clock))
  letI : ∀k,Fintype (out.tm.Γ k) := PlanarHom.FiniteReachableAlphabetMachines.alphabetFintype
    (Classical.choice ContextualCountingInitialization.fp_extract)
  let first := PlanarHom.OraclePrecomposition.machine pre.toTM2ComputableAux inner
  let n := clock.eval x.length
  let input := ContextualCountingInitialization.inputCodec.encode (ContextualCountingInitialization.initialData clock x)
  let result := stateCodec.encode (x,((f x : ℤ),(f x : ℤ)))
  have hN : (f x : ℤ) ≤ (2:ℤ)^n := by exact_mod_cast bound x
  have h0 : (0:ℤ) ≤ f x := Int.natCast_nonneg _
  have law : EstimateLaw (f x) (2^n) (fun I => estimate G query post oracle (x,I)) := by
    intro I hI hlt
    obtain ⟨z,hz,hnorm⟩ := ho.1 ((RelationalOracle.circuitCodec G).encode (query (x,I)))
      (query (x,I)) ((RelationalOracle.circuitCodec G).decode_encode _)
    have hv : (answer G oracle (query (x,I))).value = z := by
      apply BitEncoding.ValidWord.value_eq
      change BitEncoding.rat.decode (answer G oracle (query (x,I))).raw = some z
      dsimp only [answer,BitEncoding.ValidWord.raw]
      split
      · exact hz
      · rename_i h
        exact False.elim (h ⟨z,hz⟩)
    simpa only [estimate,hv] using accurate x I z hI hlt hnorm
  obtain ⟨s,t,qs,hr,ht,hgood⟩ := ContextualCountingOracleReduction.run
    G K query post hq hp p oracle ho x n (f x) h0 hN (safe x) law
  change inner.Run oracle (inner.initial input) (inner.final result) s t qs at hr
  have hpre := pre.outputsFun x
  have hpost := out.outputsFun (x,((f x : ℤ),(f x : ℤ)))
  have hfirst := PlanarHom.OraclePrecomposition.run pre.toTM2ComputableAux inner
    x input result _ hpre hr
  have hfinal := PlanarHom.OraclePostcomposition.run first out.toTM2ComputableAux
    x result (BitEncoding.nat.encode (f x)) hfirst _ hpost
  refine ⟨_,_,qs,hfinal,?_,hgood⟩
  have hsize : input.length ≤ (outputLengthPolynomial pre).eval x.length :=
    encoded_output_length_le pre x
  have hcost : t ≤ (ContextualCountingOracleReduction.time G query post hq hp p).eval
      ((outputLengthPolynomial pre).eval x.length) :=
    ht.trans (natPolynomial_monotone _ hsize)
  have hI : Contains (f x) (2^n) ((f x : ℤ),(f x : ℤ)) := ⟨h0,le_rfl,le_rfl,hN⟩
  have hinterval := CountingAdaptiveMachine.interval_size n (f x) _ hI
  have hresult : result.length ≤ (C 2*X+C 6*clock+C 14).eval x.length := by
    simp only [result,stateCodec,BitEncoding.prod_length,BitEncoding.bits,id_eq,
      eval_add,eval_mul,eval_C,eval_X]
    dsimp only [n] at hinterval
    omega
  have hpostTime := hpost.steps_le_m.trans (natPolynomial_monotone out.time hresult)
  have hpreTime := hpre.steps_le_m
  simp only [time,eval_add,eval_comp]
  simpa only [eval_add,pre,out,BitEncoding.bits,id_eq] using Nat.add_le_add (Nat.add_le_add hpreTime hcost) hpostTime

/-- The same finite program also tolerates arbitrary untyped, unbounded answers
at zero amplitudes, since every actual query is proved nonzero. -/
theorem computes_unrestrictedZero (G : Library) (K : ℝ) (f : Complexity.CountingFunction)
    (clock : Polynomial ℕ) (bound : ∀x, f x ≤ (2:ℕ)^(clock.eval x.length))
    (query : State → RelationalOracle.Instance G) (post : State × ℚ → ℚ)
    (hq : FP stateCodec (RelationalOracle.circuitCodec G) query)
    (hp : FP (stateCodec.prod BitEncoding.rat) BitEncoding.rat post)
    (safe : ∀x I,Contains (f x) (2^(clock.eval x.length)) I → I.1 < I.2 →
      (query (x,I)).amplitude ≠ 0)
    (accurate : ∀x I z,Contains (f x) (2^(clock.eval x.length)) I → I.1 < I.2 →
      NormApprox K (query (x,I)).amplitude z → ∃w : ℚ,
        |w - (((f x : ℤ) - shift I : ℤ) : ℚ)| ≤ 1/64 ∧
        post ((x,I),z)/(17/16) ≤ w ∧ w ≤ (17/16)*post ((x,I),z)) :
    RelationalOracle.ComputesUnrestrictedZero (RelationalOracle.physicalEncoding G) K
      (machine G clock query post hq hp) (fun x => BitEncoding.nat.encode (f x)) :=
  (computes G K f clock bound query post hq hp safe accurate).unrestrictedZero

end AmplitudeNorm.CountingOracleReduction
