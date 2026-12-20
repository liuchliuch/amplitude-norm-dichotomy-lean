import AmplitudeNorm.PhysicalModel
import PlanarHom.OracleRunExtensionality

/-! Relation-oracle boundary for fixed libraries. Encoding efficiency and construction
of a reduction are deliberately separate obligations, not assumed simulations. -/
namespace AmplitudeNorm.RelationalOracle

abbrev Word := PlanarHom.Complexity.Bits
abbrev Machine := PlanarHom.Complexity.OracleTM2

structure Instance (G : Library) where
  width : ℕ
  circuit : Circuit G width
  input : Bits width
  output : Bits width

noncomputable def Instance.amplitude {G : Library} (i : Instance G) : ℂ :=
  i.circuit.amplitude i.input i.output

/-- Encoding interface instantiated by the binary circuit and rational codecs.
Round-trip faithfulness rules out conflating distinct physical instances. -/
structure Encoding (G : Library) where
  encode : Instance G → Word
  decode : Word → Option (Instance G)
  faithful : ∀ i, decode (encode i) = some i
  encodeRat : ℚ → Word
  decodeRat : Word → Option ℚ
  faithfulRat : ∀ z, decodeRat (encodeRat z) = some z

 theorem Encoding.injective {G : Library} (E : Encoding G) :
    Function.Injective E.encode := by
  intro i j h
  have := congrArg E.decode h
  simpa only [E.faithful, Option.some.injEq] using this

/-- Invalid words have no relation obligation. Valid inputs always require a
nonnegative rational, including at amplitude zero. -/
def Answers {G : Library} (E : Encoding G) (K : ℝ) (oracle : Word → Word) : Prop :=
  ∀ q i, E.decode q = some i → ∃ z, E.decodeRat (oracle q) = some z ∧
    NormApprox K i.amplitude z

/-- A fixed output convention shared by all oracles in this class. -/
def AdmissibleWithBound {G : Library} (E : Encoding G) (K : ℝ)
    (answerBound : Polynomial ℕ) (oracle : Word → Word) : Prop :=
  Answers E K oracle ∧ ∀ q i, E.decode q = some i →
    (oracle q).length ≤ answerBound.eval q.length

/-- Each oracle may have its own output-length polynomial. -/
def Admissible {G : Library} (E : Encoding G) (K : ℝ) (oracle : Word → Word) : Prop :=
  ∃ answerBound, AdmissibleWithBound E K answerBound oracle

noncomputable def NonzeroQuery {G : Library} (E : Encoding G) (q : Word) : Prop :=
  ∃ i, E.decode q = some i ∧ i.amplitude ≠ 0

/-- Actual finite machine executions, with all communication charged. -/
def ComputesWithBound {G : Library} (E : Encoding G) (K : ℝ)
    (answerBound : Polynomial ℕ) (m : Machine) (f : Word → Word)
    (p : Polynomial ℕ) : Prop :=
  ∀ oracle, AdmissibleWithBound E K answerBound oracle → ∀ x, ∃ steps cost qs,
    m.Run oracle (m.initial x) (m.final (f x)) steps cost qs ∧
    cost ≤ p.eval x.length ∧ ∀ q a, (q, a) ∈ qs → NonzeroQuery E q

/-- One machine works for every fixed polynomial answer budget.
Its running-time polynomial may depend on that budget, as in Definition 2.1. -/
def Computes {G : Library} (E : Encoding G) (K : ℝ)
    (m : Machine) (f : Word → Word) : Prop :=
  ∀ answerBound, ∃ runtimeBound,
    ComputesWithBound E K answerBound m f runtimeBound

/-- The transcript records the actual answers of the original oracle. -/
theorem transcript_answers {m : Machine} {o : Word → Word} {c d : m.Cfg}
    {s t : ℕ} {qs : PlanarHom.Complexity.OracleTM2.Transcript} (h : m.Run o c d s t qs) :
    ∀ q a, (q, a) ∈ qs → o q = a := by
  induction h with
  | refl => simp
  | ordinary _ _ _ ih => exact ih
  | query next hq hr ih =>
    intro q a ha
    rcases List.mem_cons.mp ha with he | he
    · cases he
      rfl
    · exact ih q a he

/-- Changing arbitrary zero-amplitude answers preserves the entire run, cost,
output and transcript, provided every actual query is nonzero and the oracles
agree there. Merely satisfying the same approximation relation is NOT agreement. -/
theorem replace_zero_answers {G : Library} (E : Encoding G)
    {m : Machine} {o replacement : Word → Word} {c d : m.Cfg}
    {s t : ℕ} {qs : PlanarHom.Complexity.OracleTM2.Transcript} (h : m.Run o c d s t qs)
    (nonzero : ∀ q a, (q, a) ∈ qs → NonzeroQuery E q)
    (agree : ∀ q, NonzeroQuery E q → replacement q = o q) :
    m.Run replacement c d s t qs := by
  apply h.changeOracle
  intro q a ha
  exact (agree q (nonzero q a ha)).trans (transcript_answers h q a ha)

/-- Materialized query and answer lengths are bounded by the actual run cost. -/
theorem communication_bound {m : Machine} {o : Word → Word} {c d : m.Cfg}
    {s t : ℕ} {qs : PlanarHom.Complexity.OracleTM2.Transcript} (h : m.Run o c d s t qs)
    {q a : Word} (ha : (q, a) ∈ qs) : q.length ≤ t ∧ a.length ≤ t := by
  have := h.query_answer_length_le ha
  omega

end AmplitudeNorm.RelationalOracle
