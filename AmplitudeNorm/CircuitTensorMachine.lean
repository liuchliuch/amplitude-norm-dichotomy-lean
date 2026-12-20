import AmplitudeNorm.CircuitTensor
import AmplitudeNorm.CountingCompilerPrimitives

/-! Literal serialization and genuine finite-machine construction of a fixed
tensor power. No circuit matrices are evaluated by the compiler. -/
namespace AmplitudeNorm.CircuitTensorMachine
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open RelationalOracle

def shiftGate (offset : ℕ) (g : RawGate) : RawGate :=
  (g.1, g.2.map (offset + ·))

def parallelRaw (a b : RawInstance) : RawInstance :=
  (a.1+b.1, a.2.1 ++ b.2.1.map (shiftGate a.1),
    a.2.2.1 ++ b.2.2.1, a.2.2.2 ++ b.2.2.2)

def powerRaw (r : RawInstance) : ℕ → RawInstance
  | 0 => (0,[],[],[])
  | t+1 => parallelRaw (powerRaw r t) r

def parallel {G : Library} (a b : Instance G) : Instance G :=
  ⟨a.width+b.width, CircuitTensor.parallel a.circuit b.circuit,
    CircuitTensor.join a.input b.input, CircuitTensor.join a.output b.output⟩

def power {G : Library} (i : Instance G) (t : ℕ) : Instance G :=
  ⟨CircuitTensor.powerWidth i.width t, CircuitTensor.power i.circuit t,
    CircuitTensor.powerBits i.input t, CircuitTensor.powerBits i.output t⟩

@[simp] theorem parallel_amplitude {G : Library} (a b : Instance G) :
    (parallel a b).amplitude = a.amplitude*b.amplitude :=
  CircuitTensor.parallel_amplitude _ _ _ _ _ _

@[simp] theorem power_amplitude {G : Library} (i : Instance G) (t : ℕ) :
    (power i t).amplitude = i.amplitude^t := CircuitTensor.power_amplitude _ _ _ _

theorem parallel_raw {G : Library} (a b : Instance G) :
    instanceRaw (parallel a b) = parallelRaw (instanceRaw a) (instanceRaw b) := by
  have hl : (fun g : PlacedGate G a.width =>
      gateRaw (CircuitTensor.embedGate (CircuitTensor.left a.width b.width) g)) = gateRaw := rfl
  have hr : (fun g : PlacedGate G b.width =>
      gateRaw (CircuitTensor.embedGate (CircuitTensor.right a.width b.width) g)) =
      fun g => shiftGate a.width (gateRaw g) := by
    funext g
    simp [gateRaw, shiftGate, CircuitTensor.embedGate, CircuitTensor.right,
      List.map_ofFn]
    rfl
  simp only [instanceRaw, parallel, parallelRaw, CircuitTensor.parallel,
    CircuitTensor.embed, List.map_append, List.map_map, CircuitTensor.join,
    List.ofFn_fin_append, Function.comp_def, hl, hr]

theorem power_raw {G : Library} (i : Instance G) (t : ℕ) :
    instanceRaw (power i t) = powerRaw (instanceRaw i) t := by
  induction t with
  | zero => simp [power, powerRaw, instanceRaw, CircuitTensor.power,
      CircuitTensor.powerWidth, CircuitTensor.powerBits]
  | succ t ih =>
    change instanceRaw (parallel (power i t) i) = _
    rw [parallel_raw, ih]
    rfl

theorem fp_shiftGate : FP (BitEncoding.nat.prod rawGateCodec) rawGateCodec
    (fun p => shiftGate p.1 p.2) := by
  have ho := fp_fst BitEncoding.nat rawGateCodec
  have hg := fp_snd BitEncoding.nat rawGateCodec
  have ht := hg.comp (fp_fst BitEncoding.nat BitEncoding.nat.list)
  have hw := hg.comp (fp_snd BitEncoding.nat BitEncoding.nat.list)
  have hm := ListContextMachines.fp_mapWithContext BitEncoding.nat BitEncoding.nat
    BitEncoding.nat (fun p => p.1+p.2) BinaryArithmetic.fp_addition
  exact ht.pair ((ho.pair hw).comp hm)

theorem fp_parallelRaw : FP (rawInstanceCodec.prod rawInstanceCodec) rawInstanceCodec
    (fun p => parallelRaw p.1 p.2) := by
  let tails := rawGateCodec.list.prod (BitEncoding.bool.list.prod BitEncoding.bool.list)
  have ha := fp_fst rawInstanceCodec rawInstanceCodec
  have hb := fp_snd rawInstanceCodec rawInstanceCodec
  have hn := fp_fst BitEncoding.nat tails
  have hr := fp_snd BitEncoding.nat tails
  have hg := hr.comp (fp_fst rawGateCodec.list (BitEncoding.bool.list.prod BitEncoding.bool.list))
  have hbits := hr.comp (fp_snd rawGateCodec.list (BitEncoding.bool.list.prod BitEncoding.bool.list))
  have hx := hbits.comp (fp_fst BitEncoding.bool.list BitEncoding.bool.list)
  have hy := hbits.comp (fp_snd BitEncoding.bool.list BitEncoding.bool.list)
  have hw := ((ha.comp hn).pair (hb.comp hn)).comp BinaryArithmetic.fp_addition
  have hshift := ((ha.comp hn).pair (hb.comp hg)).comp
    (ListContextMachines.fp_mapWithContext BitEncoding.nat rawGateCodec rawGateCodec
      (fun p => shiftGate p.1 p.2) fp_shiftGate)
  have hgs := ((ha.comp hg).pair hshift).comp (ListMutationMachines.fp_append rawGateCodec)
  have hxs := ((ha.comp hx).pair (hb.comp hx)).comp (ListMutationMachines.fp_append BitEncoding.bool)
  have hys := ((ha.comp hy).pair (hb.comp hy)).comp (ListMutationMachines.fp_append BitEncoding.bool)
  exact hw.pair (hgs.pair (hxs.pair hys))

/-- Fixed t is part of the finite program, not part of an exponential unary
expansion of the input. Every emitted gate and endpoint bit is charged. -/
theorem fp_powerRaw (t : ℕ) : FP rawInstanceCodec rawInstanceCodec (fun r => powerRaw r t) := by
  induction t with
  | zero => exact fp_const _ _ (0,[],[],[])
  | succ t ih => exact (ih.pair (fp_id _)).comp fp_parallelRaw

theorem fp_power (G : Library) (t : ℕ) :
    FP (circuitCodec G) (circuitCodec G) (fun i => power i t) := by
  have hr : FP (circuitCodec G) rawInstanceCodec instanceRaw :=
    fp_code_view _ _ _ (fun _ => rfl)
  exact (hr.comp (fp_powerRaw t)).transportOutput
    (fun i => congrArg rawInstanceCodec.encode (power_raw i t).symm)

end AmplitudeNorm.CircuitTensorMachine
