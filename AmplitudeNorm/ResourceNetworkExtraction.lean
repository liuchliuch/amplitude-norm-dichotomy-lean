import AmplitudeNorm.ResourceNetworkWord
import AmplitudeNorm.CompilerResourceExtraction

/-! From the compiler's actual natural-tag word to a complete physical local
resource instance. The pin, tensor, extractor, and endpoints all have literal
raw-code machines, with exact agreement with the existing gadget semantics. -/
noncomputable section
namespace AmplitudeNorm.ResourceNetworkMachine
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open RelationalOracle PhysicalCompilerWord CircuitTensor
open CompilerResourceExtraction MonomialMachineLists
open MatrixWordEntryMachine (finEncoding)

/-- Invalid natural tags select an actual empty identity gadget. -/
def totalLetters {G : Library} {k t : ℕ} (letters : Fin t → Gadget G k k) :
    Fin (t+1) → Gadget G k k := Fin.lastCases (identity G k) letters

def compileNat {G : Library} {k t : ℕ} (letters : Fin t → Gadget G k k) (w : List ℕ) :
    Gadget G k k := compile (totalLetters letters) (w.map (MatrixWordEntryMachine.rawLetter t))

theorem compileNat_map_val {G : Library} {k t : ℕ} (letters : Fin t → Gadget G k k)
    (w : List (Fin t)) : compileNat letters (w.map Fin.val) = compile letters w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [compileNat, List.map_cons, MatrixWordEntryMachine.rawLetter_val, compile]
    change GadgetComposition.compose (compileNat letters (w.map Fin.val))
      (totalLetters letters i.castSucc) = _
    rw [ih]
    simp [totalLetters]

theorem fp_compileNat {G : Library} {k t : ℕ} (letters : Fin t → Gadget G k k) :
    FP BitEncoding.nat.list codec (fun w => raw (compileNat letters w)) :=
  (ListMapMachines.fp_map BitEncoding.nat (finEncoding (t+1))
    (MatrixWordEntryMachine.rawLetter t) MatrixWordEntryMachine.fp_rawLetter).comp
      (fp_compile (totalLetters letters))

def inputAddress {m : ℕ} (r : Raw) (j : Fin m) : ℕ := lookup (inputs r) j.val 0
def outputAddress {n : ℕ} (r : Raw) (j : Fin n) : ℕ := lookup (outputs r) j.val 0

theorem fp_inputAddress {m : ℕ} (j : Fin m) : FP codec BitEncoding.nat (fun r => inputAddress r j) :=
  (fp_inputs.pair (fp_const _ _ j.val)).comp (fp_lookup BitEncoding.nat 0)
theorem fp_outputAddress {n : ℕ} (j : Fin n) : FP codec BitEncoding.nat (fun r => outputAddress r j) :=
  (fp_outputs.pair (fp_const _ _ j.val)).comp (fp_lookup BitEncoding.nat 0)

def pinInput {m : ℕ} (x : Bits m) (r : Raw) : Raw :=
  ((width r, gates r, patch inputAddress x (List.finRange m) r (initial r), final r), [], outputs r)

theorem pinInput_raw {G : Library} {m n : ℕ} (T : Gadget G m n) (x : Bits m) :
    pinInput x (raw T) = raw (T.pinInput x) := by
  have hp := patch_ofFn inputAddress x (raw T) T.inputPorts
    (fun j => by simp [inputAddress, inputs, raw]) T.initialBits
  unfold pinInput
  change ((T.width, T.circuit.map gateRaw, patch inputAddress x (List.finRange m) (raw T)
    (List.ofFn T.initialBits), List.ofFn T.finalBits), [], List.ofFn (fun j => (T.outputPorts j).val)) = _
  rw [hp]
  simp [raw, Gadget.pinInput]
  rfl

theorem fp_pinInput {m : ℕ} (x : Bits m) : FP codec codec (pinInput x) := by
  have hp := ((fp_id codec).pair fp_initial).comp
    (fp_patch inputAddress x fp_inputAddress (List.finRange m))
  exact (fp_width.pair (fp_gates.pair (hp.pair fp_final))).pair
    ((fp_const _ BitEncoding.nat.list []).pair fp_outputs)

/-- Add a fixed number of empty data wires; there is no physical identity gate. -/
def tensorIdentity (a : ℕ) (r : Raw) : Raw :=
  let fresh := List.ofFn (fun i : Fin a => width r + i.val)
  ((width r+a, gates r, initial r ++ List.replicate a false, final r ++ List.replicate a false),
    inputs r ++ fresh, outputs r ++ fresh)

theorem tensorIdentity_raw {G : Library} {m n : ℕ} (T : Gadget G m n) (a : ℕ) :
    tensorIdentity a (raw T) = raw (GadgetTensor.tensor T (identity G a)) := by
  have hp {z : ℕ} (e : Fin z ↪ Fin T.width) :
      List.ofFn (fun j => (GadgetTensor.ports e (Function.Embedding.refl (Fin a)) j).val) =
        List.ofFn (fun j => (e j).val) ++ List.ofFn (fun i : Fin a => T.width+i.val) := by
    rw [← List.ofFn_fin_append]
    congr 1
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · change (GadgetTensor.ports e (Function.Embedding.refl (Fin a)) (left z a i)).val = _
      rw [GadgetTensor.ports_left]
      simp [left]
    · change (GadgetTensor.ports e (Function.Embedding.refl (Fin a)) (right z a i)).val = _
      rw [GadgetTensor.ports_right]
      simp [right]
  simp [tensorIdentity, raw, width, gates, initial, final, inputs, outputs,
    GadgetTensor.tensor, identity, CircuitTensor.parallel, CircuitTensor.embed,
    gateRaw, CircuitTensor.embedGate, CircuitTensor.join,
    List.ofFn_fin_append, List.map_map, Function.comp_def]
  exact ⟨fun _ _ => rfl, (hp T.inputPorts).symm, (hp T.outputPorts).symm⟩

theorem fp_tensorIdentity (a : ℕ) : FP codec codec (tensorIdentity a) := by
  have haddr (i : Fin a) : FP codec BitEncoding.nat (fun r => width r + i.val) :=
    (fp_width.pair (fp_const _ _ i.val)).comp BinaryArithmetic.fp_addition
  have hf := CountingCompilerPrimitives.fp_literalList codec BitEncoding.nat
    ((List.finRange a).map (fun i r => width r+i.val)) (by
      intro f hf
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
      exact haddr i)
  have hf' : FP codec BitEncoding.nat.list
      (fun r => List.ofFn (fun i : Fin a => width r+i.val)) := by
    simpa only [List.map_map, List.finRange, List.map_ofFn, Function.comp_def, id_eq] using hf
  have hi := (fp_initial.pair (fp_const _ BitEncoding.bool.list (List.replicate a false))).comp
    (ListMutationMachines.fp_append BitEncoding.bool)
  have ho := (fp_final.pair (fp_const _ BitEncoding.bool.list (List.replicate a false))).comp
    (ListMutationMachines.fp_append BitEncoding.bool)
  have hip := (fp_inputs.pair hf').comp (ListMutationMachines.fp_append BitEncoding.nat)
  have hop := (fp_outputs.pair hf').comp (ListMutationMachines.fp_append BitEncoding.nat)
  exact (((fp_width.pair (fp_const _ _ a)).comp BinaryArithmetic.fp_addition).pair
    (fp_gates.pair (hi.pair ho))).pair (hip.pair hop)

/-- The extracted local gadget itself, still exposing all its physical inputs. -/
def extracted {G : Library} {k a b t : ℕ} (letters : Fin t → Gadget G k k)
    (x : Bits k) (D : Gadget G (k+a) b) (w : List ℕ) : Gadget G (0+a) b :=
  attachExtract ((compileNat letters w).pinInput x) D

theorem fp_extracted {G : Library} {k a b t : ℕ} (letters : Fin t → Gadget G k k)
    (x : Bits k) (D : Gadget G (k+a) b) :
    FP BitEncoding.nat.list codec (fun w => raw (extracted letters x D w)) := by
  have h := (((fp_compileNat letters).comp (fp_pinInput x)).comp (fp_tensorIdentity a)).comp (fp_extend D)
  apply h.congr
  intro w
  simp only [Function.comp_apply, pinInput_raw, tensorIdentity_raw, extend_raw]
  rfl

/-- Close a gadget by computational endpoints without altering any physical gate. -/
def physicalInstance {G : Library} {m n : ℕ} (T : Gadget G m n) (x : Bits m) (y : Bits n) : Instance G :=
  ⟨T.width, T.circuit, fillPorts T.inputPorts T.initialBits x,
    fillPorts T.outputPorts T.finalBits y⟩

@[simp] theorem instance_amplitude {G : Library} {m n : ℕ} (T : Gadget G m n)
    (x : Bits m) (y : Bits n) : (physicalInstance T x y).amplitude = T.matrix y x := rfl

def finish {m n : ℕ} (x : Bits m) (y : Bits n) (r : Raw) : RawInstance :=
  (width r, gates r, patch inputAddress x (List.finRange m) r (initial r),
    patch outputAddress y (List.finRange n) r (final r))

theorem finish_raw {G : Library} {m n : ℕ} (T : Gadget G m n) (x : Bits m) (y : Bits n) :
    finish x y (raw T) = instanceRaw (physicalInstance T x y) := by
  have hi := patch_ofFn inputAddress x (raw T) T.inputPorts
    (fun j => by simp [inputAddress, inputs, raw]) T.initialBits
  have ho := patch_ofFn outputAddress y (raw T) T.outputPorts
    (fun j => by simp [outputAddress, outputs, raw]) T.finalBits
  unfold finish
  change (T.width, T.circuit.map gateRaw,
    patch inputAddress x (List.finRange m) (raw T) (List.ofFn T.initialBits),
    patch outputAddress y (List.finRange n) (raw T) (List.ofFn T.finalBits)) = _
  rw [hi,ho]
  rfl

theorem fp_finish {m n : ℕ} (x : Bits m) (y : Bits n) : FP codec rawInstanceCodec (finish x y) := by
  have hi := ((fp_id codec).pair fp_initial).comp
    (fp_patch inputAddress x fp_inputAddress (List.finRange m))
  have ho := ((fp_id codec).pair fp_final).comp
    (fp_patch outputAddress y fp_outputAddress (List.finRange n))
  exact fp_width.pair (fp_gates.pair (hi.pair ho))

/-- The local resource compiler emits an actual, valid physical query code in
FP. It takes exactly the natural-tag word emitted by the density compiler. -/
theorem fp_extracted_instance {G : Library} {k a b t : ℕ} (letters : Fin t → Gadget G k k)
    (x : Bits k) (D : Gadget G (k+a) b) (u : Bits (0+a)) (v : Bits b) :
    FP BitEncoding.nat.list (circuitCodec G)
      (fun w => physicalInstance (extracted letters x D w) u v) := by
  have h := (fp_extracted letters x D).comp (fp_finish u v)
  exact h.transportOutput (fun w => congrArg rawInstanceCodec.encode (finish_raw _ u v))

end AmplitudeNorm.ResourceNetworkMachine
