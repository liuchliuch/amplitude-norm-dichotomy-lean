import AmplitudeNorm.OracleCanonical
import AmplitudeNorm.CountingAdaptiveMachine
import AmplitudeNorm.EncodingCircuit
import AmplitudeNorm.ZeroUnrestrictedOracle
import PlanarHom.NonadaptiveReductionCompiler
import PlanarHom.RestrictedListFoldMachines
set_option backward.isDefEq.respectTransparency false


/-! A literal physical-oracle round compiler. The original input is retained
in the live state, and oracle answers may use any successfully decoded rational
representation. All local arithmetic and normalization use actual TM2s. -/
namespace AmplitudeNorm.ContextualCountingOracleReduction
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open AmplitudeNorm.CountingRecovery AmplitudeNorm.CountingRecoveryMachine
open AmplitudeNorm.CountingUpdateMachine

abbrev State := PlanarHom.Complexity.Bits × Interval
abbrev stateCodec := BitEncoding.bits.prod intervalCodec
abbrev Answer := BitEncoding.ValidWord BitEncoding.rat
abbrev answerCodec := BitEncoding.ValidWord.encoding BitEncoding.rat

def prepare (G : Library) (query : State → RelationalOracle.Instance G) (s : State) :
    State × List (RelationalOracle.Instance G) :=
  (s, if s.2.1 < s.2.2 then [query s] else [])

noncomputable def finish (post : State × ℚ → ℚ) (p : State × List Answer) : State :=
  (p.1.1, if p.1.2.1 < p.1.2.2 then
    update p.1.2 (post (p.1, (p.2.headD (BitEncoding.ValidWord.canonical BitEncoding.rat 0)).value))
    else p.1.2)

def step (estimate : State → ℚ) (s : State) : State :=
  (s.1, CountingRecovery.step (fun I => estimate (s.1,I)) s.2)

theorem fp_prepare (G : Library) (query : State → RelationalOracle.Instance G)
    (hq : FP stateCodec (RelationalOracle.circuitCodec G) query) :
    FP stateCodec (stateCodec.prod (RelationalOracle.circuitCodec G).list) (prepare G query) := by
  have one := (hq.pair (fp_const stateCodec (RelationalOracle.circuitCodec G).list [])).comp
    (PlanarHom.ListMutationMachines.fp_cons (RelationalOracle.circuitCodec G))
  exact (fp_id stateCodec).pair
    (((fp_snd BitEncoding.bits intervalCodec).comp fp_lt).ite one
      (fp_const stateCodec (RelationalOracle.circuitCodec G).list []))

theorem fp_finish (post : State × ℚ → ℚ)
    (hp : FP (stateCodec.prod BitEncoding.rat) BitEncoding.rat post) :
    FP (stateCodec.prod answerCodec.list) stateCodec (finish post) := by
  have old := fp_fst stateCodec answerCodec.list
  have input := old.comp (fp_fst BitEncoding.bits intervalCodec)
  have intv := old.comp (fp_snd BitEncoding.bits intervalCodec)
  have head := (fp_snd stateCodec answerCodec.list).comp
    (PlanarHom.ListDecompositionMachines.fp_headD answerCodec
      (BitEncoding.ValidWord.canonical BitEncoding.rat 0))
  have rational := head.comp (show FP answerCodec BitEncoding.rat BitEncoding.ValidWord.value from
    ⟨OracleCanonical.ratNormalizer⟩)
  have updated := (intv.pair ((old.pair rational).comp hp)).comp fp_update
  exact input.pair ((intv.comp fp_lt).ite updated intv)

noncomputable def answer (G : Library) (oracle : RelationalOracle.Word → RelationalOracle.Word)
    (q : RelationalOracle.Instance G) : Answer := by
  classical
  exact if h : ∃z, BitEncoding.rat.decode (oracle ((RelationalOracle.circuitCodec G).encode q)) = some z
    then ⟨oracle ((RelationalOracle.circuitCodec G).encode q),h⟩
    else BitEncoding.ValidWord.canonical BitEncoding.rat 0

noncomputable def estimate (G : Library) (query : State → RelationalOracle.Instance G)
    (post : State × ℚ → ℚ) (oracle : RelationalOracle.Word → RelationalOracle.Word) (s : State) : ℚ :=
  post (s,(answer G oracle (query s)).value)

def source (G : Library) (oracle : RelationalOracle.Word → RelationalOracle.Word) : PromiseProblem where
  valid := RelationalOracle.NonzeroQuery (RelationalOracle.physicalEncoding G)
  value := oracle

def target (good : State → Prop) (estimate : State → ℚ) : PromiseProblem where
  valid q := ∃s, good s ∧ stateCodec.encode s = q
  value q := stateCodec.encode (step estimate ((stateCodec.decode q).getD ([],(0,0))))

/-- A full relational round: the code has no oracle, answer-budget, or unknown
count advice. The promise only certifies which real query is nonzero. -/
noncomputable def reduction (G : Library) (K : ℝ)
    (query : State → RelationalOracle.Instance G) (post : State × ℚ → ℚ)
    (hq : FP stateCodec (RelationalOracle.circuitCodec G) query)
    (hp : FP (stateCodec.prod BitEncoding.rat) BitEncoding.rat post)
    (good : State → Prop)
    (safe : ∀s,good s → s.2.1 < s.2.2 → (query s).amplitude ≠ 0)
    (p : Polynomial ℕ) (oracle : RelationalOracle.Word → RelationalOracle.Word)
    (ho : RelationalOracle.AdmissibleWithBound (RelationalOracle.physicalEncoding G) K p oracle) :
    PromisePolyTimeTuringReduction (target good (estimate G query post oracle)) (source G oracle) := by
  let ans := answer G oracle
  have correct : ∀q, (source G oracle).valid ((RelationalOracle.circuitCodec G).encode q) →
      (source G oracle).value ((RelationalOracle.circuitCodec G).encode q) = answerCodec.encode (ans q) := by
    intro q _
    have hd := (RelationalOracle.circuitCodec G).decode_encode q
    obtain ⟨z,hz,_⟩ := ho.1 _ q hd
    have hex : ∃z, BitEncoding.rat.decode (oracle ((RelationalOracle.circuitCodec G).encode q)) = some z := ⟨z,hz⟩
    dsimp only [source,answerCodec,BitEncoding.ValidWord.encoding,BitEncoding.ValidWord.raw,ans,answer]
    split
    · rfl
    · contradiction
  exact nonadaptiveReduction stateCodec stateCodec (RelationalOracle.circuitCodec G)
    answerCodec stateCodec (target good (estimate G query post oracle)) (source G oracle)
    (prepare G query) ans (finish post) (Classical.choice (fp_prepare G query hq))
    (Classical.choice (fp_finish post hp))
    (fun raw _ => (stateCodec.decode raw).getD ([],(0,0)))
    (by rintro raw ⟨s,hs,rfl⟩; simp [stateCodec.decode_encode])
    (by
      rintro raw ⟨s,hs,rfl⟩ q hmem
      simp only [stateCodec.decode_encode,Option.getD_some,prepare] at hmem
      split_ifs at hmem with hn
      · have he := List.mem_singleton.mp hmem
        subst q
        exact ⟨query s,(RelationalOracle.circuitCodec G).decode_encode _,safe s hs hn⟩
      · simp at hmem)
    correct
    (by
      rintro raw ⟨s,hs,rfl⟩
      simp only [stateCodec.decode_encode,Option.getD_some]
      by_cases hn : s.2.1 < s.2.2 <;>
        simp [prepare,finish,target,step,CountingRecovery.step,estimate,ans,hn,stateCodec.decode_encode])
    p
    (by
      rintro q ⟨i,hi,hn⟩
      exact ho.2 q i hi)

open Turing PlanarHom.MachineComposition

noncomputable def preprocessing (G : Library) (query : State → RelationalOracle.Instance G)
    (hq : FP stateCodec (RelationalOracle.circuitCodec G) query) :=
  PlanarHom.FiniteReachableAlphabetMachines.restrictComputer (Classical.choice (fp_prepare G query hq))

noncomputable def recovery (post : State × ℚ → ℚ)
    (hp : FP (stateCodec.prod BitEncoding.rat) BitEncoding.rat post) :=
  PlanarHom.FiniteReachableAlphabetMachines.restrictComputer (Classical.choice (fp_finish post hp))

noncomputable def roundMachine (G : Library) (query : State → RelationalOracle.Instance G)
    (post : State × ℚ → ℚ)
    (hq : FP stateCodec (RelationalOracle.circuitCodec G) query)
    (hp : FP (stateCodec.prod BitEncoding.rat) BitEncoding.rat post) : OracleTM2 := by
  let pre := preprocessing G query hq
  let recovered := recovery post hp
  letI : ∀k,Fintype (pre.tm.Γ k) :=
    PlanarHom.FiniteReachableAlphabetMachines.alphabetFintype (Classical.choice (fp_prepare G query hq))
  letI : ∀k,Fintype (recovered.tm.Γ k) :=
    PlanarHom.FiniteReachableAlphabetMachines.alphabetFintype (Classical.choice (fp_finish post hp))
  exact PlanarHom.OraclePostcomposition.machine
    (PlanarHom.OraclePrecomposition.machine pre.toTM2ComputableAux PlanarHom.ContextualOracleBatch.machine)
    recovered.toTM2ComputableAux

noncomputable def roundTime (G : Library) (query : State → RelationalOracle.Instance G)
    (post : State × ℚ → ℚ)
    (hq : FP stateCodec (RelationalOracle.circuitCodec G) query)
    (hp : FP (stateCodec.prod BitEncoding.rat) BitEncoding.rat post) (p : Polynomial ℕ) : Polynomial ℕ :=
  let pre := preprocessing G query hq
  let recovered := recovery post hp
  let P := outputLengthPolynomial pre
  pre.time + (contextualBatchTime p).comp P +
    recovered.time.comp ((contextualBatchOutputTime p).comp P)

/-- Definitional program independence: the physical oracle and its bound never
enter finite control, and neither does the semantic invariant. -/
theorem reduction_machine (G : Library) (K : ℝ)
    (query : State → RelationalOracle.Instance G) (post : State × ℚ → ℚ)
    (hq : FP stateCodec (RelationalOracle.circuitCodec G) query)
    (hp : FP (stateCodec.prod BitEncoding.rat) BitEncoding.rat post)
    (good : State → Prop)
    (safe : ∀s,good s → s.2.1 < s.2.2 → (query s).amplitude ≠ 0)
    (p : Polynomial ℕ) (oracle : RelationalOracle.Word → RelationalOracle.Word)
    (ho : RelationalOracle.AdmissibleWithBound (RelationalOracle.physicalEncoding G) K p oracle) :
    (reduction G K query post hq hp good safe p oracle ho).machine = roundMachine G query post hq hp := rfl

theorem reduction_time (G : Library) (K : ℝ)
    (query : State → RelationalOracle.Instance G) (post : State × ℚ → ℚ)
    (hq : FP stateCodec (RelationalOracle.circuitCodec G) query)
    (hp : FP (stateCodec.prod BitEncoding.rat) BitEncoding.rat post)
    (good : State → Prop)
    (safe : ∀s,good s → s.2.1 < s.2.2 → (query s).amplitude ≠ 0)
    (p : Polynomial ℕ) (oracle : RelationalOracle.Word → RelationalOracle.Word)
    (ho : RelationalOracle.AdmissibleWithBound (RelationalOracle.physicalEncoding G) K p oracle) :
    (reduction G K query post hq hp good safe p oracle ho).time = roundTime G query post hq hp p := rfl


noncomputable def machine (G : Library) (query : State → RelationalOracle.Instance G)
    (post : State × ℚ → ℚ)
    (hq : FP stateCodec (RelationalOracle.circuitCodec G) query)
    (hp : FP (stateCodec.prod BitEncoding.rat) BitEncoding.rat post) : OracleTM2 :=
  PlanarHom.OracleReductionComposition.composeMachine PlanarHom.BoundedIterationMachine.machine
    (roundMachine G query post hq hp)

open Polynomial
noncomputable def outerTime : Polynomial ℕ :=
  X * (C 2 * (C 8 * X + C 14) + C 3) + C 2

noncomputable def time (G : Library) (query : State → RelationalOracle.Instance G)
    (post : State × ℚ → ℚ)
    (hq : FP stateCodec (RelationalOracle.circuitCodec G) query)
    (hp : FP (stateCodec.prod BitEncoding.rat) BitEncoding.rat post) (p : Polynomial ℕ) : Polynomial ℕ :=
  PlanarHom.OracleSubstitution.timePolynomial PlanarHom.BoundedIterationMachine.machine outerTime
    (roundTime G query post hq hp p)

theorem iterate_step (e : State → ℚ) (i : ℕ) (x : PlanarHom.Complexity.Bits) (I : Interval) :
    (step e)^[i] (x,I) = (x,(CountingRecovery.step (fun J => e (x,J)))^[i] I) := by
  induction i generalizing I with
  | zero => rfl
  | succ i ih => simpa only [Function.iterate_succ_apply,step] using ih (CountingRecovery.step (fun J => e (x,J)) I)

/-- Complete physical-oracle adaptive run with retained original input and
literal raw-answer normalization. Every communication cost and nonzero query
is inherited through actual OracleTM2 substitution. -/
theorem run (G : Library) (K : ℝ)
    (query : State → RelationalOracle.Instance G) (post : State × ℚ → ℚ)
    (hq : FP stateCodec (RelationalOracle.circuitCodec G) query)
    (hp : FP (stateCodec.prod BitEncoding.rat) BitEncoding.rat post)
    (p : Polynomial ℕ) (oracle : RelationalOracle.Word → RelationalOracle.Word)
    (ho : RelationalOracle.AdmissibleWithBound (RelationalOracle.physicalEncoding G) K p oracle)
    (x : PlanarHom.Complexity.Bits) (n : ℕ) (N : ℤ) (h0 : 0 ≤ N) (hN : N ≤ (2:ℤ)^n)
    (safe : ∀I,Contains N (2^n) I → I.1 < I.2 → (query (x,I)).amplitude ≠ 0)
    (law : EstimateLaw N (2^n) (fun I => estimate G query post oracle (x,I))) :
    let input := (BitEncoding.unaryNat.prod stateCodec).encode (n+1,(x,(0,(2:ℤ)^n)))
    ∃s t qs, (machine G query post hq hp).Run oracle
      ((machine G query post hq hp).initial input)
      ((machine G query post hq hp).final (stateCodec.encode (x,(N,N)))) s t qs ∧
      t ≤ (time G query post hq hp p).eval input.length ∧
      ∀q a,(q,a)∈qs → RelationalOracle.NonzeroQuery (RelationalOracle.physicalEncoding G) q := by
  dsimp only
  let est := estimate G query post oracle
  let good : State → Prop := fun s => s.1=x ∧ Contains N (2^n) s.2
  have hs : ∀s,good s → s.2.1 < s.2.2 → (query s).amplitude ≠ 0 := by
    rintro ⟨y,I⟩ ⟨hy,hI⟩ hlt
    change y = x at hy
    subst y
    exact safe I hI hlt
  let r := reduction G K query post hq hp good hs p oracle ho
  let input := (BitEncoding.unaryNat.prod stateCodec).encode (n+1,(x,(0,(2:ℤ)^n)))
  let L := 2*x.length+6*n+14
  have hstart : Contains N (2^n) (0,(2:ℤ)^n) := ⟨le_rfl,h0,hN,le_rfl⟩
  have hiter (i : ℕ) : good ((step est)^[i] (x,(0,(2:ℤ)^n))) := by
    rw [iterate_step]
    refine ⟨rfl,?_⟩
    rw [←CountingAdaptiveMachine.recover_eq_iterate]
    exact recover_contains law i _ hstart
  have size : ∀i,i≤n+1 → (stateCodec.encode ((step est)^[i] (x,(0,(2:ℤ)^n)))).length ≤ L := by
    intro i _
    have h := CountingAdaptiveMachine.interval_size n N _ (hiter i).2
    rw [iterate_step] at h ⊢
    simp only [stateCodec,BitEncoding.prod_length,BitEncoding.bits,id_eq]
    dsimp only [Prod.snd] at h
    dsimp [L]
    omega
  let e := BitEncoding.restrict stateCodec good
  let advance : {s // good s} → {s // good s} := fun s => ⟨step est s.val,by
    obtain ⟨⟨y,I⟩,hy,hI⟩ := s
    change y = x at hy
    subst y
    exact ⟨rfl,(step_correct law I hI).1⟩⟩
  let initial : {s // good s} := ⟨(x,(0,(2:ℤ)^n)),rfl,hstart⟩
  have hval (i : ℕ) : (advance^[i] initial).val = (step est)^[i] (x,(0,(2:ℤ)^n)) := by
    induction i with
    | zero => rfl
    | succ i ih => simpa only [Function.iterate_succ_apply',advance,ih]
  have rsize : ∀i,i≤n+1 → (e.encode (advance^[i] initial)).length ≤ L := by
    intro i hi
    change (stateCodec.encode (advance^[i] initial).val).length ≤ L
    rw [hval]
    exact size i hi
  obtain ⟨s,t,qs,hr,ht,hgood⟩ := PlanarHom.BoundedIterationMachine.run
    (e:=e) (f:=advance) (n+1) initial L rsize
  have outputs : ∀q,(∃z : {s // good s},e.encode z=q) → ∃s t qs,
      r.machine.Run oracle (r.machine.initial q)
        (r.machine.final (PlanarHom.BoundedIterationMachine.typedOracle e advance q)) s t qs ∧
      t ≤ r.time.eval q.length ∧ ∀q a,(q,a)∈qs → (source G oracle).valid q := by
    rintro q ⟨z,rfl⟩
    simpa only [PlanarHom.BoundedIterationMachine.typedOracle_encode,e,BitEncoding.restrict,
      advance,target,stateCodec.decode_encode,Option.getD_some] using
      r.computes oracle (by intro q hq; rfl) (stateCodec.encode z.val) ⟨z.val,z.property,rfl⟩
  have htrace : ∀q a,(q,a)∈qs → ∃z : {s // good s},e.encode z=q := by
    intro q a hqa
    obtain ⟨z,hz⟩ := hgood (q,a) hqa
    exact ⟨z,(congrArg Prod.fst hz).symm⟩
  obtain ⟨s',t',qs',hr',ht',hg'⟩ := PlanarHom.OracleReductionComposition.replace_run
    PlanarHom.BoundedIterationMachine.machine r.machine oracle r.time
    (fun q => ∃z : {s // good s},e.encode z=q) (source G oracle).valid outputs hr input.length
    (PlanarHom.OracleReductionComposition.initial_length _ input) htrace
  rw [PlanarHom.OracleReductionComposition.initial_eq,
    PlanarHom.OracleReductionComposition.final_eq] at hr'
  have hfinal : e.encode (advance^[n+1] initial) = stateCodec.encode (x,(N,N)) := by
    change stateCodec.encode (advance^[n+1] initial).val = _
    rw [hval,iterate_step,←CountingAdaptiveMachine.recover_eq_iterate,
      recover_count n N _ h0 hN law]
  rw [hfinal] at hr'
  change (machine G query post hq hp).Run oracle
    ((machine G query post hq hp).initial input)
    ((machine G query post hq hp).final (stateCodec.encode (x,(N,N)))) s' t' qs' at hr'
  refine ⟨s',t',qs',hr',ht'.trans ?_,hg'⟩
  apply PlanarHom.OracleReductionComposition.bound_polynomial
    PlanarHom.BoundedIterationMachine.machine outerTime
  apply ht.trans
  have hn : n+1 ≤ input.length := by
    simp only [input,BitEncoding.prod_length,BitEncoding.unaryNat_length]
    omega
  have hx : x.length ≤ input.length := by
    simp only [input,BitEncoding.prod_length,BitEncoding.unaryNat_length,stateCodec,BitEncoding.bits,id_eq]
    omega
  simp only [outerTime,eval_add,eval_mul,eval_C,eval_X]
  dsimp only [L]
  nlinarith

end AmplitudeNorm.ContextualCountingOracleReduction
