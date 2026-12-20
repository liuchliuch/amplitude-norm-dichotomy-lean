import AmplitudeNorm.ProductMachineTransition
import AmplitudeNorm.ProductMachineFieldSemantics
import AmplitudeNorm.CircuitCodec

/-! Finite gate dispatch for the genuine local-vector transition machine.
Invalid raw gate identifiers leave the state unchanged. -/
noncomputable section
namespace AmplitudeNorm.ProductMachineRaw
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives RelationalOracle
open ProductMachineTransition

variable (G : Library) (D : ProductMachineFieldSemantics.LocalData G)

def selectGates : List (Fin G.gateCount) → State G → RawGate → State G
  | [], s, _ => s
  | g::gs, s, a => if a.1 = g.val then
      gateStep G (D.perm g) (D.scalar g) (D.unary g) (s,a.2)
    else selectGates gs s a

def step (s : State G) (a : RawGate) : State G :=
  selectGates G D (List.finRange G.gateCount) s a

theorem fp_selectGates (gs : List (Fin G.gateCount)) :
    FP ((stateEncoding G).prod rawGateCodec) (stateEncoding G)
      (fun q => selectGates G D gs q.1 q.2) := by
  have hs := fp_fst (stateEncoding G) rawGateCodec
  have ha := fp_snd (stateEncoding G) rawGateCodec
  have hg := ha.comp (fp_fst BitEncoding.nat BitEncoding.nat.list)
  have hw := ha.comp (fp_snd BitEncoding.nat BitEncoding.nat.list)
  induction gs with
  | nil => exact hs
  | cons g gs ih =>
    have ht := (hg.pair (fp_const _ BitEncoding.nat g.val)).comp NatListSumMachines.fp_equal
    have hb := (hs.pair hw).comp (fp_gateStep G (D.perm g) (D.scalar g) (D.unary g))
    exact ht.ite hb ih

/-- A single physical gate has an actual polynomial-time framed binary machine,
including indexed reads, writes, and canonical fixed-number-field arithmetic. -/
theorem fp_step : FP ((stateEncoding G).prod rawGateCodec) (stateEncoding G)
    (fun q => step G D q.1 q.2) := fp_selectGates G D _

theorem selectGates_length (gs : List (Fin G.gateCount)) (s : State G) (a : RawGate) :
    (selectGates G D gs s a).2.length = s.2.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [selectGates]
    split_ifs
    · exact updatePorts_length G _ _ _ _ _
    · exact ih

@[simp] theorem step_length (s : State G) (a : RawGate) :
    (step G D s a).2.length = s.2.length := selectGates_length G D _ _ _

/-- Raw execution does not allocate amplitudes for computational basis states. -/
def run (gates : List RawGate) (s : State G) : State G := gates.foldl (step G D) s

@[simp] theorem run_length (gates : List RawGate) (s : State G) :
    (run G D gates s).2.length = s.2.length := by
  induction gates generalizing s with
  | nil => rfl
  | cons g gs ih =>
    change (run G D gs (step G D s g)).2.length = _
    rw [ih, step_length]

end AmplitudeNorm.ProductMachineRaw
