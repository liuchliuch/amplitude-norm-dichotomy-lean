import AmplitudeNorm.CountingFoundation
import AmplitudeNorm.EncodingCircuit
import AmplitudeNorm.ZeroUnrestrictedOracle
import AmplitudeNorm.FixedFieldCoordinates

/-!
# Machine-level statement of the amplitude-norm dichotomy

This file states the fixed-factor magnitude result using finite machines, concrete
binary input/output encodings and the proved fixed field of the supplied gate
library. The statement is defined separately from its proof in
`RecoveryOriginalDichotomy.amplitudeNormDichotomy`.

The hard endpoint uses the explicit answer-length-budget convention documented
in `RelationalOracle.ComputesUnrestrictedZero`, and requires every actual query
to be nonzero. At zero, even untyped and arbitrarily long answers are permitted.
-/
namespace AmplitudeNorm.TargetStatement
open PlanarHom.Complexity

noncomputable def exactValue {G : Library} (i : RelationalOracle.Instance G) : G.fixedField :=
  i.circuit.fieldEval i.output i.input

@[simp] theorem exactValue_coe {G : Library} (i : RelationalOracle.Instance G) :
    (exactValue i : ℂ) = i.amplitude := rfl

/-- Genuine deterministic TM2 polynomial time for the exact field output. -/
def ExactAmplitudeFP (G : Library) : Prop :=
  FP (RelationalOracle.circuitCodec G) G.fieldEncoding exactValue

/-- Every original #P counting function reduces using the concrete physical
amplitude relation, with no zero queries and actual charged communication. -/
def NormRelationSharpPHard (G : Library) (K : ℝ) : Prop :=
  ∀ f : Complexity.CountingFunction, Complexity.IsSharpP f →
    ∃ machine : RelationalOracle.Machine,
      RelationalOracle.ComputesUnrestrictedZero (RelationalOracle.physicalEncoding G) K machine
        (fun x => BitEncoding.nat.encode (f x))

/-- The fixed-factor magnitude dichotomy, proved in `RecoveryOriginalDichotomy`. -/
def AmplitudeNormDichotomy : Prop :=
  ∀ G : Library,
    (G.IsEasy → ExactAmplitudeFP G) ∧
    (¬ G.IsEasy → ∀ K : ℝ, 1 < K → NormRelationSharpPHard G K)

end AmplitudeNorm.TargetStatement
