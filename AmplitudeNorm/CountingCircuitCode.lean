import AmplitudeNorm.ShiftedCountingCircuit
import AmplitudeNorm.CircuitCodec

/-! Executable reference-circuit descriptions. Their constructors contain only
finite gate tags and ordered injective wire lists; algebraic matrices occur only
in the noncomputable interpretation into PhysicalModel. This is executable Lean
code, not a claimed TM2 compiler or a polynomial-time-machine certificate. -/
namespace AmplitudeNorm.CountingCircuitCode
open CountingReferenceGates

abbrev gateArity : Fin 5 → ℕ := ![1,3,1,2,1]

structure GateCode (n : ℕ) where
  gate : Fin 5
  wires : Fin (gateArity gate) ↪ Fin n

abbrev Code (n : ℕ) := List (GateCode n)

noncomputable def GateCode.realize {n : ℕ} (g : GateCode n) : PlacedGate library n :=
  ⟨g.gate, g.wires⟩

noncomputable def realize {n : ℕ} (C : Code n) : Circuit library n := C.map GateCode.realize

def GateCode.embed {m n : ℕ} (e : Fin m ↪ Fin n) (g : GateCode m) : GateCode n :=
  ⟨g.gate,g.wires.trans e⟩

def embed {m n : ℕ} (e : Fin m ↪ Fin n) (C : Code m) : Code n := C.map (GateCode.embed e)

@[simp] theorem realize_length {n : ℕ} (C : Code n) : (realize C).length = C.length := by
  simp [realize]

@[simp] theorem realize_append {n : ℕ} (C D : Code n) :
    realize (C ++ D) = realize C ++ realize D := by simp [realize]

theorem realize_embed {m n : ℕ} (e : Fin m ↪ Fin n) (C : Code m) :
    realize (embed e C) = CircuitTensor.embed e (realize C) := by
  simp only [realize, embed, CircuitTensor.embed, List.map_map]
  rfl

def classicalGate {n : ℕ} : ReversibleBooleanCompiler.Gate n → GateCode n
  | .flip t => ⟨2, ReversibleBooleanCompiler.onePort t⟩
  | .cx c t h => ⟨3, ReversibleBooleanCompiler.twoPorts c t h⟩
  | .ccx a b t hab hat hbt => ⟨1, ReversibleBooleanCompiler.threePorts a b t hab hat hbt⟩

def classicalCode {n : ℕ} (C : ReversibleBooleanCompiler.Program n) : Code n :=
  C.map classicalGate

theorem realize_classical {n : ℕ} (C : ReversibleBooleanCompiler.Program n) :
    realize (classicalCode C) = ReversibleBooleanCompiler.physical C := by
  simp only [realize, classicalCode, List.map_map, ReversibleBooleanCompiler.physical]
  congr 1
  funext g
  cases g <;> rfl

def singleH : Code 1 := [⟨0, Function.Embedding.refl _⟩]

def hLayer : (n : ℕ) → Code n
  | 0 => []
  | n+1 => embed (CircuitTensor.left n 1) (hLayer n) ++
      embed (CircuitTensor.right n 1) singleH

theorem realize_hLayer (n : ℕ) : realize (hLayer n) = CountingHadamardLayer.layer n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hLayer, realize_append, realize_embed, realize_embed, ih]
    rfl

def phaseCode {n : ℕ} (wire : Fin n) (enabled : Bool) : Code n :=
  if enabled then [⟨4, ReversibleBooleanCompiler.onePort wire⟩] else []

theorem realize_phase {n : ℕ} (wire : Fin n) (enabled : Bool) :
    realize (phaseCode wire enabled) = CountingPhaseGate.optionalPhase wire enabled := by
  cases enabled <;> rfl

def inputPorts (d : Counting.CookLevin.Instance) :
    Fin d.arity ↪ Fin (ReversibleBooleanCompiler.Instance.width d) :=
  Fin.castLEEmb (by unfold ReversibleBooleanCompiler.Instance.width; omega)

def reference (c : Counting.CookLevin.Instance) (threshold : ℕ) (phase : Bool) :
    Code (ReversibleBooleanCompiler.Instance.width (ShiftedCountingPredicate.shifted c threshold)) :=
  let d := ShiftedCountingPredicate.shifted c threshold
  let h := embed (inputPorts d) (hLayer d.arity)
  let center := classicalCode (ReversibleBooleanCompiler.Instance.cleanEvaluator d) ++
    phaseCode (inputPorts d (Fin.last c.arity)) phase
  h ++ center ++ h

theorem realize_reference (c : Counting.CookLevin.Instance) (threshold : ℕ) (phase : Bool) :
    realize (reference c threshold phase) = ShiftedCountingCircuit.reference c threshold phase := by
  simp only [reference, realize_append, realize_embed, realize_hLayer,
    realize_classical, realize_phase]
  rfl

/-- This produces the literal gate list without evaluating an algebraic number. -/
def circuit (c : Counting.CookLevin.Instance) (k : ℤ) :
    Code (ReversibleBooleanCompiler.Instance.width (ShiftedCountingPredicate.shifted c k.natAbs)) :=
  reference c k.natAbs (decide (0 < k))

theorem realize_circuit (c : Counting.CookLevin.Instance) (k : ℤ) :
    realize (circuit c k) = ShiftedCountingCircuit.circuit c k :=
  realize_reference c k.natAbs (decide (0 < k))

/-- Gate tags and all ordered wire addresses, as an ordinary executable list. -/
def describe {n : ℕ} (C : Code n) : List (ℕ × List ℕ) :=
  C.map (fun g => (g.gate.val, List.ofFn (fun j => (g.wires j).val)))

@[simp] theorem describe_length {n : ℕ} (C : Code n) : (describe C).length = C.length := by
  simp [describe]

theorem circuit_length_bound (c : Counting.CookLevin.Instance) (k : ℤ) :
    (circuit c k).length ≤ 22*c.gates.length + 112*c.arity + 314 := by
  rw [← realize_length, realize_circuit]
  exact (ShiftedCountingCircuit.shifted_resources c k).1

/-- Executable code interpreted in the physical model has the exact requested
amplitude. There is no reversible-evaluator or realizability premise. -/
theorem circuit_amplitude (c : Counting.CookLevin.Instance) (k : ℤ)
    (hl : -((2 : ℤ)^c.arity) ≤ k) (hu : k ≤ (2 : ℤ)^c.arity) :
    (realize (circuit c k)).amplitude (ShiftedCountingCircuit.initial c k)
      (ShiftedCountingCircuit.final c k) =
        ((c.count : ℂ) - (k : ℂ)) / (2 : ℂ)^(c.arity+1) := by
  rw [realize_circuit]
  exact ShiftedCountingCircuit.shifted_amplitude c k hl hu

def inputBits (c : Counting.CookLevin.Instance) (k : ℤ) :
    Bits (ReversibleBooleanCompiler.Instance.width (ShiftedCountingPredicate.shifted c k.natAbs)) :=
  fun _ => false

def outputBits (c : Counting.CookLevin.Instance) (k : ℤ) :
    Bits (ReversibleBooleanCompiler.Instance.width (ShiftedCountingPredicate.shifted c k.natAbs)) :=
  Function.update (inputBits c k)
    (ReversibleBooleanCompiler.Instance.flagWire (ShiftedCountingPredicate.shifted c k.natAbs)) true

/-- All wire addresses and both complete computational boundaries. -/
def rawInstance (c : Counting.CookLevin.Instance) (k : ℤ) : RelationalOracle.RawInstance :=
  (ReversibleBooleanCompiler.Instance.width (ShiftedCountingPredicate.shifted c k.natAbs),
    describe (circuit c k), List.ofFn (inputBits c k), List.ofFn (outputBits c k))

noncomputable def oracleInstance (c : Counting.CookLevin.Instance) (k : ℤ) :
    RelationalOracle.Instance library :=
  ⟨ReversibleBooleanCompiler.Instance.width (ShiftedCountingPredicate.shifted c k.natAbs),
    realize (circuit c k), inputBits c k, outputBits c k⟩

theorem rawInstance_eq (c : Counting.CookLevin.Instance) (k : ℤ) :
    rawInstance c k = RelationalOracle.instanceRaw (oracleInstance c k) := by
  simp only [rawInstance, oracleInstance, RelationalOracle.instanceRaw, realize,
    List.map_map, describe]
  rfl

/-- Concrete binary output, in the project's existing explicit circuit codec. -/
def encode (c : Counting.CookLevin.Instance) (k : ℤ) : List Bool :=
  RelationalOracle.rawInstanceCodec.encode (rawInstance c k)

theorem decode_encode (c : Counting.CookLevin.Instance) (k : ℤ) :
    (RelationalOracle.circuitCodec library).decode (encode c k) = some (oracleInstance c k) := by
  rw [encode, rawInstance_eq]
  exact (RelationalOracle.circuitCodec library).decode_encode (oracleInstance c k)

theorem encoded_amplitude (c : Counting.CookLevin.Instance) (k : ℤ)
    (hl : -((2 : ℤ)^c.arity) ≤ k) (hu : k ≤ (2 : ℤ)^c.arity) :
    (oracleInstance c k).amplitude = ((c.count : ℂ) - (k : ℂ)) / (2 : ℂ)^(c.arity+1) :=
  circuit_amplitude c k hl hu

end AmplitudeNorm.CountingCircuitCode
