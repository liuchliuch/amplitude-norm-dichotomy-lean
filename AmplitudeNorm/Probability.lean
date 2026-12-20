import AmplitudeNorm.OracleTotalityRecoveryEndpoint
import AmplitudeNorm.OracleCanonical
import AmplitudeNorm.RationalRootMachine
import PlanarHom.FiniteReachableAlphabetMachines
import PlanarHom.OraclePostcomposition
import PlanarHom.OracleReductionComposition

/-!
# Fixed-factor approximation of complete output probabilities

An oracle request for a magnitude is implemented by one request for the
probability of the same outcome, followed by rational normalization and
a polynomial-time square-root estimate. The machine code is independent
of the answer-length budget. Every external query has positive probability.
-/

noncomputable section
namespace AmplitudeNorm.Probability

open RelationalOracle (Word Machine physicalEncoding NonzeroQuery)
open PlanarHom.Complexity PlanarHom.MachineComposition
open PlanarHom.OracleReductionComposition

/-- The Born probability is the square of the transition amplitude's norm. -/
def Approx (K : ℝ) (a : ℂ) (z : ℚ) : Prop :=
  0 ≤ z ∧ (a ≠ 0 → ‖a‖ ^ 2 / K ≤ (z : ℝ) ∧ (z : ℝ) ≤ K * ‖a‖ ^ 2)

def Answer (K : ℝ) (a : ℂ) (budget : ℕ) (raw : Word) : Prop :=
  (∃ z, BitEncoding.rat.decode raw = some z ∧ Approx K a z) ∧ raw.length ≤ budget

/-- A typed total oracle may return any nonnegative rational at zero. -/
def AdmissibleWithBound (G : Library) (K : ℝ) (p : Polynomial ℕ)
    (oracle : Word → Word) : Prop :=
  ∀ q i, (physicalEncoding G).decode q = some i →
    Answer K i.amplitude (p.eval q.length) (oracle q)

/-- The reduction also allows arbitrary binary strings of any length at zero. -/
def PositiveAdmissibleWithBound (G : Library) (K : ℝ) (p : Polynomial ℕ)
    (oracle : Word → Word) : Prop :=
  ∀ q i, (physicalEncoding G).decode q = some i → 0 < ‖i.amplitude‖ ^ 2 →
    Answer K i.amplitude (p.eval q.length) (oracle q)

def PositiveQuery (G : Library) (q : Word) : Prop :=
  ∃ i, (physicalEncoding G).decode q = some i ∧ 0 < ‖i.amplitude‖ ^ 2

def ComputesUnrestrictedZero (G : Library) (K : ℝ) (m : Machine) (f : Word → Word) : Prop :=
  ∀ answerBound : Polynomial ℕ, ∃ runtimeBound : Polynomial ℕ,
    ∀ oracle, PositiveAdmissibleWithBound G K answerBound oracle → ∀ x, ∃ steps cost qs,
      m.Run oracle (m.initial x) (m.final (f x)) steps cost qs ∧
      cost ≤ runtimeBound.eval x.length ∧ ∀ q a, (q,a) ∈ qs → PositiveQuery G q

theorem sqrt_factor {K : ℝ} (hK : 1 < K) : 1 < Real.sqrt K := by
  simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hK

theorem square_approx {K : ℝ} (hK : 1 < K) {a : ℂ} {z : ℚ}
    (hz : NormApprox (Real.sqrt K) a z) : Approx K a (z ^ 2) := by
  refine ⟨sq_nonneg z, fun ha => ?_⟩
  obtain ⟨hl, hu⟩ := hz.2 ha
  have hz0 : (0 : ℝ) ≤ z := by exact_mod_cast hz.1
  have hl' := pow_le_pow_left₀ (div_nonneg (norm_nonneg a) (Real.sqrt_nonneg K)) hl 2
  have hu' := pow_le_pow_left₀ hz0 hu 2
  simpa only [Rat.cast_pow, div_pow, mul_pow, Real.sq_sqrt (zero_le_one.trans hK.le)]
    using And.intro hl' hu'

/-- Precision zero gives an upper estimate within a factor of two. -/
def rootEstimate (z : ℚ) : ℚ := RationalRootMachine.root 2 z 0

theorem fp_rootEstimate : FP BitEncoding.rat BitEncoding.rat rootEstimate :=
  ((fp_id BitEncoding.rat).pair (fp_const _ BitEncoding.unaryNat 0)).comp
    (RationalRootMachine.fp_root 2)

theorem estimate_approx {K : ℝ} (hK : 1 < K) {a : ℂ} {z : ℚ}
    (hz : Approx K a z) : NormApprox (2 * Real.sqrt K) a (rootEstimate z) := by
  refine ⟨RationalRootMachine.root_nonnegative _ _ _, fun ha => ?_⟩
  have hK' := sqrt_factor hK
  have hK0 := zero_lt_one.trans hK'
  have hz0 : (0 : ℝ) ≤ z := by exact_mod_cast hz.1
  have hroot := RationalRootMachine.root_bounds_relative 2 (by decide) z hz.1 _
    (Real.sqrt_nonneg _) (Real.sq_sqrt hz0) 0
  norm_num only [pow_zero, div_one, one_add_one_eq_two] at hroot
  have hl : ‖a‖ / Real.sqrt K ≤ Real.sqrt (z : ℝ) := by
    apply (pow_le_pow_iff_left₀ (div_nonneg (norm_nonneg a) hK0.le)
      (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [div_pow, Real.sq_sqrt (zero_le_one.trans hK.le), Real.sq_sqrt hz0]
    exact (hz.2 ha).1
  have hu : Real.sqrt (z : ℝ) ≤ Real.sqrt K * ‖a‖ := by
    apply (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _)
      (mul_nonneg hK0.le (norm_nonneg a)) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hK.le), Real.sq_sqrt hz0]
    exact (hz.2 ha).2
  refine ⟨(div_le_div_of_nonneg_left (norm_nonneg a) hK0 (by linarith)).trans
    (hl.trans hroot.1), hroot.2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by norm_num)

/-- Successful decodings retain the original input word, including padding. -/
def readAnswer (raw : Word) : BitEncoding.ValidWord BitEncoding.rat :=
  match hd : BitEncoding.rat.decode raw with
  | some z => ⟨raw, z, hd⟩
  | none => BitEncoding.ValidWord.canonical BitEncoding.rat 0

theorem readAnswer_spec {raw : Word} {z : ℚ} (hd : BitEncoding.rat.decode raw = some z) :
    (readAnswer raw).raw = raw ∧ (readAnswer raw).value = z := by
  have h : (readAnswer raw).raw = raw := by
    unfold readAnswer
    split
    · rfl
    · simp_all
  exact ⟨h, BitEncoding.ValidWord.value_eq (by rw [h, hd])⟩

def transform (f : ℚ → ℚ) (raw : Word) : Word :=
  BitEncoding.rat.encode (f (readAnswer raw).value)

theorem fp_transform {f : ℚ → ℚ} (hf : FP BitEncoding.rat BitEncoding.rat f) :
    FP (BitEncoding.ValidWord.encoding BitEncoding.rat) BitEncoding.rat
      (fun w => f w.value) :=
  (show FP (BitEncoding.ValidWord.encoding BitEncoding.rat) BitEncoding.rat
    BitEncoding.ValidWord.value from ⟨OracleCanonical.ratNormalizer⟩).comp hf

def computer {f : ℚ → ℚ} (hf : FP BitEncoding.rat BitEncoding.rat f) :=
  PlanarHom.FiniteReachableAlphabetMachines.restrictComputer (Classical.choice (fp_transform hf))

theorem transform_spec {f : ℚ → ℚ} (hf : FP BitEncoding.rat BitEncoding.rat f)
    {raw : Word} {z : ℚ} (hd : BitEncoding.rat.decode raw = some z)
    {p : Polynomial ℕ} {n : ℕ} (h : raw.length ≤ p.eval n) :
    BitEncoding.rat.decode (transform f raw) = some (f z) ∧
    (transform f raw).length ≤ ((outputLengthPolynomial (computer hf)).comp p).eval n := by
  obtain ⟨hr, hv⟩ := readAnswer_spec hd
  refine ⟨by rw [transform, BitEncoding.rat.decode_encode, hv], ?_⟩
  rw [Polynomial.eval_comp]
  apply (encoded_output_length_le (computer hf) (readAnswer raw)).trans
  apply natPolynomial_monotone
  change (readAnswer raw).raw.length ≤ p.eval n
  rwa [hr]

/-- Squaring a bounded norm answer gives a bounded probability answer. -/
theorem exists_admissible (G : Library) (K : ℝ) (hK : 1 < K) :
    ∃ (p : Polynomial ℕ) (oracle : Word → Word), AdmissibleWithBound G K p oracle := by
  obtain ⟨p, oracle, ho⟩ := RelationalOracle.exists_admissible G (Real.sqrt K) (sqrt_factor hK)
  let hf := RationalRootMachine.fp_power 2
  refine ⟨(outputLengthPolynomial (computer hf)).comp p,
    transform (fun z => z ^ 2) ∘ oracle, ?_⟩
  intro q i hi
  obtain ⟨z, hd, hz⟩ := ho.1 q i hi
  have ht := transform_spec hf hd (ho.2 q i hi)
  exact ⟨⟨z ^ 2, ht.1, square_approx hK hz⟩, ht.2⟩


/-- The derived magnitude oracle is a mathematical function on all words.
The machine below implements it on every query the reduction can issue. -/
def normOracle (oracle : Word → Word) : Word → Word :=
  transform rootEstimate ∘ oracle

theorem normOracle_admissible {G : Library} {K : ℝ} (hK : 1 < K)
    {p : Polynomial ℕ} {oracle : Word → Word} (ho : PositiveAdmissibleWithBound G K p oracle) :
    RelationalOracle.NonzeroAdmissibleWithBound (physicalEncoding G) (2 * Real.sqrt K)
      ((outputLengthPolynomial (computer fp_rootEstimate)).comp p) (normOracle oracle) := by
  intro q i hi ha
  obtain ⟨⟨z, hd, hz⟩, hl⟩ := ho q i hi (pow_pos (norm_pos_iff.mpr ha) 2)
  have ht := transform_spec fp_rootEstimate hd hl
  exact ⟨⟨rootEstimate z, ht.1, estimate_approx hK hz⟩, ht.2⟩

local instance rootAlphabet (k : (computer fp_rootEstimate).tm.K) :
    Fintype ((computer fp_rootEstimate).tm.Γ k) :=
  PlanarHom.FiniteReachableAlphabetMachines.alphabetFintype
    (Classical.choice (fp_transform fp_rootEstimate)) k

def queryMachine : Machine :=
  PlanarHom.OraclePostcomposition.machine directQueryMachine
    (computer fp_rootEstimate).toTM2ComputableAux

def queryTime (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 2 + Polynomial.X + p + (computer fp_rootEstimate).time.comp p

/-- The singleton transcript records the original answer with its full length. -/
theorem query_run {G : Library} {K : ℝ} {p : Polynomial ℕ} {oracle : Word → Word}
    (ho : PositiveAdmissibleWithBound G K p oracle) (q : Word)
    (hq : NonzeroQuery (physicalEncoding G) q) :
    ∃ steps cost qs,
      queryMachine.Run oracle (queryMachine.initial q) (queryMachine.final (normOracle oracle q))
        steps cost qs ∧
      cost ≤ (queryTime p).eval q.length ∧ ∀ r a, (r,a) ∈ qs → PositiveQuery G r := by
  obtain ⟨i, hi, ha⟩ := hq
  have hpos := pow_pos (norm_pos_iff.mpr ha) 2
  obtain ⟨⟨z, hd, _⟩, hl⟩ := ho q i hi hpos
  let c := computer fp_rootEstimate
  have out := c.outputsFun (readAnswer (oracle q))
  change Turing.TM2OutputsInTime c.tm ((readAnswer (oracle q)).raw.map c.inputAlphabet.symm)
    (some ((normOracle oracle q).map c.outputAlphabet.symm))
    (c.time.eval (readAnswer (oracle q)).raw.length) at out
  rw [(readAnswer_spec hd).1] at out
  have hr := PlanarHom.OraclePostcomposition.run directQueryMachine c.toTM2ComputableAux
    q (oracle q) (normOracle oracle q) (directQueryMachine_run oracle q) _ out
  refine ⟨_, _, [(q, oracle q)], hr, ?_, ?_⟩
  · have htime := out.steps_le_m.trans (natPolynomial_monotone c.time hl)
    simp only [queryTime, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_comp]
    exact Nat.add_le_add (Nat.add_le_add_left hl _) htime
  · intro r a h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact ⟨i, hi, hpos⟩

/-- Replacing each call preserves the nonzero promise even for adaptive machines. -/
theorem adapt {G : Library} {K : ℝ} (hK : 1 < K) {m : Machine} {f : Word → Word}
    (hm : RelationalOracle.ComputesUnrestrictedZero (physicalEncoding G)
      (2 * Real.sqrt K) m f) :
    ComputesUnrestrictedZero G K (composeMachine m queryMachine) f := by
  intro p
  obtain ⟨t, ht⟩ := hm ((outputLengthPolynomial (computer fp_rootEstimate)).comp p)
  refine ⟨PlanarHom.OracleSubstitution.timePolynomial m t (queryTime p), ?_⟩
  intro oracle ho x
  obtain ⟨s, c, qs, hr, hc, hv⟩ := ht _ (normOracle_admissible hK ho) x
  obtain ⟨s', c', qs', hr', hc', hv'⟩ :=
    replace_run m queryMachine oracle (queryTime p) (NonzeroQuery (physicalEncoding G))
      (PositiveQuery G) (query_run ho) hr x.length (initial_length m x) hv
  rw [initial_eq, final_eq] at hr'
  exact ⟨s', c', qs', hr', hc'.trans (bound_polynomial m t (queryTime p) x.length c hc), hv'⟩

def SharpPHard (G : Library) (K : ℝ) : Prop :=
  ∀ f : Complexity.CountingFunction, Complexity.IsSharpP f →
    ∃ machine : Machine, ComputesUnrestrictedZero G K machine
      (fun x => BitEncoding.nat.encode (f x))

/-- Fixed-factor hardness for complete output probabilities. -/
theorem hard (G : Library) (hG : ¬ G.IsEasy) (K : ℝ) (hK : 1 < K) :
    SharpPHard G K := by
  intro f hf
  have h := (RecoveryOriginalDichotomy.amplitudeNormDichotomy G).2 hG
  obtain ⟨m, hm⟩ := h (2 * Real.sqrt K) (by linarith [sqrt_factor hK]) f hf
  exact ⟨composeMachine m queryMachine, adapt hK hm⟩

end AmplitudeNorm.Probability
