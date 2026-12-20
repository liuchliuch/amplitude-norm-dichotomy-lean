import AmplitudeNorm.PowerFactor
import AmplitudeNorm.EncodingCircuit
import Counting.Complexity.SharpP

/-!
# Approximation with a gate-count-dependent factor

The exponent `e = 1` gives amplitude magnitudes and `e = 2` gives output
probabilities. An oracle has obligations only on decodable instances with
at least one gate and strictly positive output probability. The transcript
condition enforces both restrictions independently of the oracle's behavior.
-/

namespace AmplitudeNorm.Amplification
open RelationalOracle (Word Machine physicalEncoding)
open PlanarHom.Complexity (BitEncoding)

def Answer (e : ℕ) (ε : ℝ) (a : ℂ) (m budget : ℕ) (raw : Word) : Prop :=
  (∃ z : ℚ, BitEncoding.rat.decode raw = some z ∧ 0 ≤ z ∧
    ‖a‖ ^ e / factor ε m ≤ (z : ℝ) ∧ (z : ℝ) ≤ factor ε m * ‖a‖ ^ e) ∧
  raw.length ≤ budget

def AdmissibleWithBound (G : Library) (e : ℕ) (ε : ℝ) (p : Polynomial ℕ)
    (oracle : Word → Word) : Prop :=
  ∀ q i, (physicalEncoding G).decode q = some i → 1 ≤ i.circuit.length →
    0 < ‖i.amplitude‖ ^ 2 →
    Answer e ε i.amplitude i.circuit.length (p.eval q.length) (oracle q)

def PositiveQuery (G : Library) (q : Word) : Prop :=
  ∃ i, (physicalEncoding G).decode q = some i ∧ 1 ≤ i.circuit.length ∧
    0 < ‖i.amplitude‖ ^ 2

/-- The same machine works for every polynomial answer budget, with all
query and answer lengths included in the cost of its run. -/
def ComputesUnrestrictedZero (G : Library) (e : ℕ) (ε : ℝ)
    (m : Machine) (f : Word → Word) : Prop :=
  ∀ answerBound : Polynomial ℕ, ∃ runtimeBound : Polynomial ℕ,
    ∀ oracle, AdmissibleWithBound G e ε answerBound oracle → ∀ x, ∃ steps cost qs,
      m.Run oracle (m.initial x) (m.final (f x)) steps cost qs ∧
      cost ≤ runtimeBound.eval x.length ∧ ∀ q a, (q,a) ∈ qs → PositiveQuery G q

def SharpPHard (G : Library) (e : ℕ) (ε : ℝ) : Prop :=
  ∀ f : List Bool → ℕ, Counting.Complexity.InSharpP (Computability.encodingList Bool) f →
    ∃ machine : Machine, ComputesUnrestrictedZero G e ε machine
      (fun x => BitEncoding.nat.encode (f x))

end AmplitudeNorm.Amplification
