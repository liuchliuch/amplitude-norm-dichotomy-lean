import AmplitudeNorm.PowerRelation
import AmplitudeNorm.AmplificationBound
import AmplitudeNorm.AmplifiedQuery
import AmplitudeNorm.QueryPadding
import AmplitudeNorm.Probability
import PlanarHom.NonadaptiveReductionCompiler

/-!
# Reducing constant-factor magnitude estimation to growing-factor estimation

A call on an m-gate circuit becomes a single physical query on t disjoint
copies and one extra gate, where t = (m+1)^d. The caller keeps t in unary.
It normalizes the returned rational and estimates its (e*t)-th root. This
works on all accepted circuit and answer encodings. The external query
always has a positive gate count, even for the empty input circuit.
-/

noncomputable section
namespace AmplitudeNorm.Amplification
open RelationalOracle (Word Machine Instance physicalEncoding circuitCodec NonzeroQuery)
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.MachineComposition PlanarHom.OracleReductionComposition
open BitEncoding (ValidWord)

variable {G : Library}

abbrev inputCodec (G : Library) := ValidWord.encoding (circuitCodec G)
abbrev answerCodec := ValidWord.encoding BitEncoding.rat

/-- The only stored context is the unary copy count. -/
def prepare (pad : Instance G) (d : ℕ) (w : ValidWord (circuitCodec G)) :
    ℕ × List (Instance G) :=
  (copies d w.value.circuit.length, [amplified pad d w.value])

theorem fp_prepare (pad : Instance G) (d : ℕ) :
    FP (inputCodec G) (BitEncoding.unaryNat.prod (circuitCodec G).list) (prepare pad d) := by
  have hp := fp_amplified G pad d
  have ht := hp.comp (fp_fst BitEncoding.unaryNat (circuitCodec G))
  have hq := hp.comp (fp_snd BitEncoding.unaryNat (circuitCodec G))
  exact ht.pair ((hq.pair (fp_const _ (circuitCodec G).list [])).comp
    (PlanarHom.ListMutationMachines.fp_cons (circuitCodec G)))

def recover (e : ℕ) (v : ℕ × List (ValidWord BitEncoding.rat)) : ℚ :=
  coarseRoot (e * v.1) (v.2.headD (ValidWord.canonical BitEncoding.rat 0)).value

theorem fp_recover (e : ℕ) :
    FP (BitEncoding.unaryNat.prod answerCodec.list) BitEncoding.rat (recover e) := by
  have ht := fp_fst BitEncoding.unaryNat answerCodec.list
  have he := fp_const (BitEncoding.unaryNat.prod answerCodec.list) BitEncoding.unaryNat e
  have degree := (he.pair ht).comp PlanarHom.UnaryPolynomialMachines.fp_mul
  have head := (fp_snd BitEncoding.unaryNat answerCodec.list).comp
    (PlanarHom.ListDecompositionMachines.fp_headD answerCodec (ValidWord.canonical BitEncoding.rat 0))
  have hz := head.comp (show FP answerCodec BitEncoding.rat ValidWord.value from
    ⟨OracleCanonical.ratNormalizer⟩)
  exact (degree.pair hz).comp fp_coarseRoot

/-- The nonzero promise is preserved by the tensor power and the padding gate. -/
theorem safe {pad : Instance G} (hlen : pad.circuit.length = 1) (hb : pad.amplitude ≠ 0)
    (d : ℕ) {i : Instance G} (ha : i.amplitude ≠ 0) :
    1 ≤ (amplified pad d i).circuit.length ∧ 0 < ‖(amplified pad d i).amplitude‖ ^ 2 := by
  rw [amplified_length, hlen, amplified_amplitude]
  exact ⟨Nat.le_add_left _ _, pow_pos (norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero _ ha) hb)) 2⟩

def answer (oracle : Word → Word) (i : Instance G) : ValidWord BitEncoding.rat :=
  Probability.readAnswer (oracle ((circuitCodec G).encode i))

def estimate (pad : Instance G) (d e : ℕ) (oracle : Word → Word) (i : Instance G) : ℚ :=
  coarseRoot (e * copies d i.circuit.length) (answer oracle (amplified pad d i)).value

/-- The value on malformed inputs is immaterial since the original reduction
only queries decodable words with nonzero amplitude. -/
def derived (pad : Instance G) (d e : ℕ) (oracle : Word → Word) (q : Word) : Word :=
  match (physicalEncoding G).decode q with
  | some i => BitEncoding.rat.encode (estimate pad d e oracle i)
  | none => []

def view (G : Library) (q : Word) (hq : NonzeroQuery (physicalEncoding G) q) :
    ValidWord (circuitCodec G) :=
  ⟨q, by obtain ⟨i, hi, _⟩ := hq; exact ⟨i, hi⟩⟩

theorem view_nonzero (G : Library) (q : Word) (hq : NonzeroQuery (physicalEncoding G) q) :
    (view G q hq).value.amplitude ≠ 0 := by
  obtain ⟨i, hi, ha⟩ := hq
  have hv : (view G q ⟨i, hi, ha⟩).value = i := ValidWord.value_eq hi
  rwa [hv]

def source (G : Library) (oracle : Word → Word) : PromiseProblem where
  valid := PositiveQuery G
  value := oracle

def target (pad : Instance G) (d e : ℕ) (oracle : Word → Word) : PromiseProblem where
  valid := NonzeroQuery (physicalEncoding G)
  value := derived pad d e oracle

/-- Compilation uses a singleton batch to retain the unary count across
a call to the physical oracle, charging all communication and computation. -/
def reduction (pad : Instance G) (d e : ℕ)
    (hlen : pad.circuit.length = 1) (hb : pad.amplitude ≠ 0)
    {ε : ℝ} {p : Polynomial ℕ} {oracle : Word → Word} (ho : AdmissibleWithBound G e ε p oracle) :
    PromisePolyTimeTuringReduction (target pad d e oracle) (source G oracle) := by
  refine nonadaptiveReduction (inputCodec G) BitEncoding.unaryNat (circuitCodec G)
    answerCodec BitEncoding.rat (target pad d e oracle) (source G oracle)
    (prepare pad d) (answer oracle) (recover e) (Classical.choice (fp_prepare pad d))
    (Classical.choice (fp_recover e)) (view G) (fun _ _ => rfl) ?_ ?_ ?_ p ?_
  · intro q h i hi
    have he := List.mem_singleton.mp hi
    subst i
    exact ⟨_, (circuitCodec G).decode_encode _, safe hlen hb d (view_nonzero G q h)⟩
  · rintro i ⟨j, hj, hlen', hpos⟩
    obtain ⟨⟨z, hd, _⟩, _⟩ := ho _ j hj hlen' hpos
    exact (Probability.readAnswer_spec hd).1.symm
  · intro q h
    have hv : (physicalEncoding G).decode q = some (view G q h).value :=
      (view G q h).decode_raw
    change _ = derived pad d e oracle q
    rw [derived, hv]
    rfl
  · rintro q ⟨i, hi, hlen', hpos⟩
    exact (ho q i hi hlen' hpos).2

/-- The code depends on the fixed gate, degree, and exponent. The oracle,
its budget, and its answers do not enter the machine description. -/
def queryMachine (pad : Instance G) (d e : ℕ) : Machine := by
  let a := Classical.choice (fp_prepare pad d)
  let b := Classical.choice (fp_recover e)
  let pre := PlanarHom.FiniteReachableAlphabetMachines.restrictComputer a
  let post := PlanarHom.FiniteReachableAlphabetMachines.restrictComputer b
  letI : ∀ k, Fintype (pre.tm.Γ k) := PlanarHom.FiniteReachableAlphabetMachines.alphabetFintype a
  letI : ∀ k, Fintype (post.tm.Γ k) := PlanarHom.FiniteReachableAlphabetMachines.alphabetFintype b
  exact PlanarHom.OraclePostcomposition.machine
    (PlanarHom.OraclePrecomposition.machine pre.toTM2ComputableAux PlanarHom.ContextualOracleBatch.machine)
    post.toTM2ComputableAux

def queryTime (pad : Instance G) (d e : ℕ) (p : Polynomial ℕ) : Polynomial ℕ :=
  let pre := PlanarHom.FiniteReachableAlphabetMachines.restrictComputer
    (Classical.choice (fp_prepare pad d))
  let post := PlanarHom.FiniteReachableAlphabetMachines.restrictComputer
    (Classical.choice (fp_recover e))
  let P := outputLengthPolynomial pre
  pre.time + (contextualBatchTime p).comp P +
    post.time.comp ((contextualBatchOutputTime p).comp P)

theorem query_run {pad : Instance G} (hlen : pad.circuit.length = 1) (hb : pad.amplitude ≠ 0)
    (d : ℕ) {e : ℕ} {ε : ℝ} {p : Polynomial ℕ} {oracle : Word → Word}
    (ho : AdmissibleWithBound G e ε p oracle) (q : Word)
    (hq : NonzeroQuery (physicalEncoding G) q) :
    ∃ s t qs,
      (queryMachine pad d e).Run oracle ((queryMachine pad d e).initial q)
        ((queryMachine pad d e).final (derived pad d e oracle q)) s t qs ∧
      t ≤ (queryTime pad d e p).eval q.length ∧ ∀ r a, (r,a) ∈ qs → PositiveQuery G r :=
  (reduction pad d e hlen hb ho).computes oracle (fun _ _ => rfl) q hq

/-- The actual charged run bounds the length of the answer supplied to
the original constant-factor oracle machine. -/
def answerBudget (pad : Instance G) (d e : ℕ) (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (machinePushBound (queryMachine pad d e).core.tm + 1) *
    queryTime pad d e p

theorem estimate_correct {pad : Instance G} (hlen : pad.circuit.length = 1) (hb : pad.amplitude ≠ 0)
    {d e : ℕ} {ε : ℝ} (he : 0 < e) (hε : 0 < ε) (hε' : ε < 1) (hd : 1 ≤ (d : ℝ) * ε)
    {p : Polynomial ℕ} {oracle : Word → Word} (ho : AdmissibleWithBound G e ε p oracle)
    {i : Instance G} (ha : i.amplitude ≠ 0) :
    NormApprox (rootFactor pad.amplitude) i.amplitude (estimate pad d e oracle i) := by
  obtain ⟨hm, hp⟩ := safe hlen hb d ha
  obtain ⟨⟨z, hz, _, hl, hu⟩, _⟩ :=
    ho _ (amplified pad d i) ((circuitCodec G).decode_encode _) hm hp
  rw [amplified_length, hlen, amplified_amplitude] at hl hu
  have ht : 0 < copies d i.circuit.length := pow_pos (Nat.succ_pos _) _
  have hn := norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero (copies d i.circuit.length) ha) hb)
  have hz' : (0 : ℝ) < z := (div_pos (pow_pos hn e) (factor_pos ε _)).trans_le hl
  rw [estimate, answer, (Probability.readAnswer_spec hz).2]
  exact coarseRoot_normApprox ht he hb (factor_le_pow hε hε' hd i.circuit.length)
    (by exact_mod_cast hz') hl hu

/-- Both the answer-size and numerical conditions hold on every nonzero query,
including noncanonical encodings of the original circuit. -/
theorem derived_admissible {pad : Instance G} (hlen : pad.circuit.length = 1)
    (hb : pad.amplitude ≠ 0) {d e : ℕ} {ε : ℝ}
    (he : 0 < e) (hε : 0 < ε) (hε' : ε < 1) (hd : 1 ≤ (d : ℝ) * ε)
    {p : Polynomial ℕ} {oracle : Word → Word} (ho : AdmissibleWithBound G e ε p oracle) :
    RelationalOracle.NonzeroAdmissibleWithBound (physicalEncoding G) (rootFactor pad.amplitude)
      (answerBudget pad d e p) (derived pad d e oracle) := by
  intro q i hi ha
  refine ⟨⟨estimate pad d e oracle i, ?_, estimate_correct hlen hb he hε hε' hd ho ha⟩, ?_⟩
  · rw [derived, hi]
    exact BitEncoding.rat.decode_encode _
  · obtain ⟨s, t, qs, hr, ht, _⟩ := query_run hlen hb d ho q ⟨i, hi, ha⟩
    simp only [answerBudget, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    exact hr.output_length_bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)

/-- Replace each call of the adaptive magnitude reduction by the amplified
query procedure. The composition theorem bounds cumulative processing and
communication costs and carries the positive-query promise through every call. -/
theorem adapt {pad : Instance G} (hlen : pad.circuit.length = 1) (hb : pad.amplitude ≠ 0)
    {d e : ℕ} {ε : ℝ} (he : 0 < e) (hε : 0 < ε) (hε' : ε < 1) (hd : 1 ≤ (d : ℝ) * ε)
    {m : Machine} {f : Word → Word}
    (hm : RelationalOracle.ComputesUnrestrictedZero (physicalEncoding G) (rootFactor pad.amplitude)
      m f) :
    ComputesUnrestrictedZero G e ε (composeMachine m (queryMachine pad d e)) f := by
  intro p
  obtain ⟨t, ht⟩ := hm (answerBudget pad d e p)
  refine ⟨PlanarHom.OracleSubstitution.timePolynomial m t (queryTime pad d e p), ?_⟩
  intro oracle ho x
  obtain ⟨s, c, qs, hr, hc, hv⟩ := ht _ (derived_admissible hlen hb he hε hε' hd ho) x
  obtain ⟨s', c', qs', hr', hc', hv'⟩ :=
    replace_run m (queryMachine pad d e) oracle (queryTime pad d e p)
      (NonzeroQuery (physicalEncoding G)) (PositiveQuery G) (query_run hlen hb d ho)
      hr x.length (initial_length m x) hv
  rw [initial_eq, final_eq] at hr'
  exact ⟨s', c', qs', hr', hc'.trans (bound_polynomial m t (queryTime pad d e p) x.length c hc), hv'⟩

/-- For every fixed positive exponent, in particular 1 and 2, the growing-factor
problem is #P-hard outside the three easy classes. Each external query has a
positive output probability and at least one gate. -/
theorem hard (G : Library) (hG : ¬ G.IsEasy) (e : ℕ) (he : 0 < e)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) : SharpPHard G e ε := by
  obtain ⟨pad, hlen, hb⟩ := exists_pad G hG
  obtain ⟨d, hd⟩ := exists_degree hε
  intro f hf
  obtain ⟨m, hm⟩ := (RecoveryOriginalDichotomy.amplitudeNormDichotomy G).2 hG
    (rootFactor pad.amplitude) (one_lt_rootFactor _) f hf
  exact ⟨composeMachine m (queryMachine pad d e), adapt hlen hb he hε hε' hd hm⟩

end AmplitudeNorm.Amplification
end
