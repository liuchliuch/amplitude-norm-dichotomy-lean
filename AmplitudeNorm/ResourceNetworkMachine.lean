import AmplitudeNorm.CircuitTensorMachine
import AmplitudeNorm.PhysicalCompilerWord
import AmplitudeNorm.MonomialMachineLists
import PlanarHom.RestrictedListFoldMachines

/-! Literal raw-code compilation of forward resource words. Every primitive
below acts on gate indices, wire addresses, and computational boundary bits;
no matrix, inverse gate, or intermediate measurement is evaluated. -/
noncomputable section
namespace AmplitudeNorm.ResourceNetworkMachine
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open RelationalOracle MonomialMachineLists CircuitTensor GadgetComposition

/-- The circuit/boundary word plus the two ordered lists of open ports. -/
abbrev Raw := RawInstance × (List ℕ × List ℕ)
def codec : BitEncoding Raw := rawInstanceCodec.prod (BitEncoding.nat.list.prod BitEncoding.nat.list)
def raw {G : Library} {m n : ℕ} (T : Gadget G m n) : Raw :=
  ((T.width, T.circuit.map gateRaw, List.ofFn T.initialBits, List.ofFn T.finalBits),
    List.ofFn (fun j => (T.inputPorts j).val), List.ofFn (fun j => (T.outputPorts j).val))

def width (r : Raw) := r.1.1
def gates (r : Raw) := r.1.2.1
def initial (r : Raw) := r.1.2.2.1
def final (r : Raw) := r.1.2.2.2
def inputs (r : Raw) := r.2.1
def outputs (r : Raw) := r.2.2

private theorem fp_instance : FP codec rawInstanceCodec Prod.fst := fp_fst _ _
private theorem fp_ports : FP codec (BitEncoding.nat.list.prod BitEncoding.nat.list) Prod.snd := fp_snd _ _
theorem fp_width : FP codec BitEncoding.nat width := fp_instance.comp (fp_fst _ _)
theorem fp_gates : FP codec rawGateCodec.list gates :=
  (fp_instance.comp (fp_snd _ _)).comp (fp_fst _ _)
theorem fp_initial : FP codec BitEncoding.bool.list initial :=
  ((fp_instance.comp (fp_snd _ _)).comp (fp_snd _ _)).comp (fp_fst _ _)
theorem fp_final : FP codec BitEncoding.bool.list final :=
  ((fp_instance.comp (fp_snd _ _)).comp (fp_snd _ _)).comp (fp_snd _ _)
theorem fp_inputs : FP codec BitEncoding.nat.list inputs := fp_ports.comp (fp_fst _ _)
theorem fp_outputs : FP codec BitEncoding.nat.list outputs := fp_ports.comp (fp_snd _ _)

/-- A fixed physical gadget's old inputs are wired to the current outputs;
its other wires have fresh addresses. The range decision concerns fixed data. -/
def routeValue {G : Library} {n p : ℕ} (U : Gadget G n p) (r : Raw) (i : Fin U.width) : ℕ :=
  if h : i ∈ Set.range U.inputPorts then lookup (outputs r) (Classical.choose h).val 0
  else width r + i.val

theorem routeValue_raw {G : Library} {m n p : ℕ}
    (T : Gadget G m n) (U : Gadget G n p) (i : Fin U.width) :
    routeValue U (raw T) i = (route T.outputPorts U.inputPorts i).val := by
  classical
  by_cases h : i ∈ Set.range U.inputPorts
  · obtain ⟨j,rfl⟩ := h
    simp [routeValue, raw, outputs, route_on, left]
  · simp [routeValue, h, route_off, width, raw, right]

theorem fp_routeValue {G : Library} {n p : ℕ} (U : Gadget G n p) (i : Fin U.width) :
    FP codec BitEncoding.nat (fun r => routeValue U r i) := by
  classical
  by_cases h : i ∈ Set.range U.inputPorts
  · simpa only [routeValue, dite_eq_left h, Function.comp_def] using
      (fp_outputs.pair (fp_const codec BitEncoding.nat (Classical.choose h).val)).comp
        (fp_lookup BitEncoding.nat 0)
  · simpa only [routeValue, dite_eq_right h, Function.comp_def] using
      (fp_width.pair (fp_const codec BitEncoding.nat i.val)).comp BinaryArithmetic.fp_addition

/-- Fixed-many explicit list writes, each performed by an actual scan. -/
def patch {u : ℕ} (addr : Raw → Fin u → ℕ) (bits : Bits u) :
    List (Fin u) → Raw → List Bool → List Bool
  | [], _, xs => xs
  | j::js, r, xs => write (patch addr bits js r xs) (addr r j) (bits j)

theorem fp_patch {u : ℕ} (addr : Raw → Fin u → ℕ) (bits : Bits u)
    (ha : ∀ j, FP codec BitEncoding.nat (fun r => addr r j)) (js : List (Fin u)) :
    FP (codec.prod BitEncoding.bool.list) BitEncoding.bool.list
      (fun q => patch addr bits js q.1 q.2) := by
  induction js with
  | nil => exact fp_snd _ _
  | cons j js ih =>
    have hr := fp_fst codec BitEncoding.bool.list
    exact (ih.pair ((hr.comp (ha j)).pair (fp_const _ BitEncoding.bool (bits j)))).comp fp_write

private def patchBits {u w : ℕ} (e : Fin u ↪ Fin w) (v : Bits u) :
    List (Fin u) → Bits w → Bits w
  | [], f => f
  | j::js, f => Function.update (patchBits e v js f) (e j) (v j)

private theorem patchBits_on {u w : ℕ} (e : Fin u ↪ Fin w) (v : Bits u)
    (js : List (Fin u)) (f : Bits w) (j : Fin u) (hj : j ∈ js) :
    patchBits e v js f (e j) = v j := by
  induction js with
  | nil => simp at hj
  | cons a js ih =>
    by_cases he : j = a
    · subst a; simp [patchBits]
    · have hn : e j ≠ e a := fun h => he (e.injective h)
      simp only [patchBits, Function.update_of_ne hn]
      exact ih ((List.mem_cons.mp hj).resolve_left he)

private theorem patchBits_off {u w : ℕ} (e : Fin u ↪ Fin w) (v : Bits u)
    (js : List (Fin u)) (f : Bits w) (i : Fin w) (hi : i ∉ Set.range e) :
    patchBits e v js f i = f i := by
  induction js with
  | nil => rfl
  | cons a js ih =>
    have hn : i ≠ e a := fun h => hi ⟨a,h.symm⟩
    simpa only [patchBits, Function.update_of_ne hn] using ih

private theorem patchBits_all {u w : ℕ} (e : Fin u ↪ Fin w) (v : Bits u) (f : Bits w) :
    patchBits e v (List.finRange u) f = fillPorts e f v := by
  funext i
  by_cases h : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    rw [patchBits_on e v _ f j (List.mem_finRange j), fillPorts_on_port]
  · rw [patchBits_off e v _ f i h, fillPorts_off_port _ _ _ _ h]

theorem patch_ofFn {u w : ℕ} (addr : Raw → Fin u → ℕ) (v : Bits u)
    (r : Raw) (e : Fin u ↪ Fin w) (ha : ∀ j, addr r j = (e j).val)
    (f : Bits w) : patch addr v (List.finRange u) r (List.ofFn f) =
      List.ofFn (fillPorts e f v) := by
  have h (js : List (Fin u)) : patch addr v js r (List.ofFn f) =
      List.ofFn (patchBits e v js f) := by
    induction js with
    | nil => rfl
    | cons j js ih => rw [patch, ih, ha j, write_ofFn]; rfl
  rw [h, patchBits_all]

/-- Exact raw extension. All old gates keep their addresses; only the new
fixed gate list is routed. Postselection bits are patched at the final boundary. -/
def extend {G : Library} {n p : ℕ} (U : Gadget G n p) (r : Raw) : Raw :=
  ((width r + U.width,
    gates r ++ U.circuit.map (fun g =>
      (g.gate.val, List.ofFn (fun j => routeValue U r (g.wires j)))),
    initial r ++ List.ofFn U.initialBits,
    patch (routeValue U) U.finalBits (List.finRange U.width) r
      (final r ++ List.ofFn U.initialBits)),
    inputs r, List.ofFn (fun j => routeValue U r (U.outputPorts j)))

theorem extend_raw {G : Library} {m n p : ℕ} (T : Gadget G m n) (U : Gadget G n p) :
    extend U (raw T) = raw (compose T U) := by
  have hg : (fun g : PlacedGate G T.width =>
      gateRaw (embedGate (left T.width U.width) g)) = gateRaw := rfl
  have hr : (fun g : PlacedGate G U.width =>
      gateRaw (embedGate (route T.outputPorts U.inputPorts) g)) =
      fun g => (g.gate.val, List.ofFn (fun j => routeValue U (raw T) (g.wires j))) := by
    funext g
    simp only [gateRaw, embedGate, routeValue_raw]
    rfl
  have hp := patch_ofFn (routeValue U) U.finalBits (raw T)
    (route T.outputPorts U.inputPorts) (routeValue_raw T U)
    (join T.finalBits U.initialBits)
  simp only [join, List.ofFn_fin_append] at hp
  unfold extend
  change ((T.width + U.width,
    T.circuit.map gateRaw ++ U.circuit.map (fun g =>
      (g.gate.val, List.ofFn (fun j => routeValue U (raw T) (g.wires j)))),
    List.ofFn T.initialBits ++ List.ofFn U.initialBits,
    patch (routeValue U) U.finalBits (List.finRange U.width) (raw T)
      (List.ofFn T.finalBits ++ List.ofFn U.initialBits)),
    List.ofFn (fun j => (T.inputPorts j).val),
    List.ofFn (fun j => routeValue U (raw T) (U.outputPorts j))) = _
  rw [hp]
  simp only [raw, compose, embed, List.map_append, List.map_map, Function.comp_def,
    hg, hr, join, List.ofFn_fin_append]
  congr 1
  congr 1
  congr 1
  funext j
  exact routeValue_raw T U (U.outputPorts j)

theorem fp_extend {G : Library} {n p : ℕ} (U : Gadget G n p) :
    FP codec codec (extend U) := by
  have hw := (fp_width.pair (fp_const codec BitEncoding.nat U.width)).comp BinaryArithmetic.fp_addition
  have hliteral {α β : Type} (eb : BitEncoding β) (xs : List α) (f : Raw → α → β)
      (hf : ∀ i ∈ xs, FP codec eb (fun r => f r i)) :
      FP codec eb.list (fun r => xs.map (f r)) := by
    have h := CountingCompilerPrimitives.fp_literalList codec eb
      (xs.map (fun i r => f r i)) (by
        intro g hg
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        exact hf i hi)
    simpa only [List.map_map, Function.comp_def] using h
  have hroute (g : PlacedGate G U.width) : FP codec rawGateCodec
      (fun r => (g.gate.val, List.ofFn (fun j => routeValue U r (g.wires j)))) := by
    have h := hliteral BitEncoding.nat (List.finRange (G.arity g.gate))
      (fun r j => routeValue U r (g.wires j)) (fun j _ => fp_routeValue U (g.wires j))
    have he : FP codec BitEncoding.nat.list
        (fun r => List.ofFn (fun j => routeValue U r (g.wires j))) := by
      simpa only [List.finRange, List.map_ofFn, Function.comp_def, id_eq] using h
    exact (fp_const codec BitEncoding.nat g.gate.val).pair he
  have hnew := hliteral rawGateCodec U.circuit
    (fun r g => (g.gate.val, List.ofFn (fun j => routeValue U r (g.wires j)))) (fun g _ => hroute g)
  have hg := (fp_gates.pair hnew).comp (ListMutationMachines.fp_append rawGateCodec)
  have hi := (fp_initial.pair (fp_const codec BitEncoding.bool.list (List.ofFn U.initialBits))).comp
    (ListMutationMachines.fp_append BitEncoding.bool)
  have hb := (fp_final.pair (fp_const codec BitEncoding.bool.list (List.ofFn U.initialBits))).comp
    (ListMutationMachines.fp_append BitEncoding.bool)
  have hf := ((fp_id codec).pair hb).comp (fp_patch (routeValue U) U.finalBits
    (fp_routeValue U) (List.finRange U.width))
  have ho := hliteral BitEncoding.nat (List.finRange p)
    (fun r j => routeValue U r (U.outputPorts j)) (fun j _ => fp_routeValue U (U.outputPorts j))
  have ho' : FP codec BitEncoding.nat.list
      (fun r => List.ofFn (fun j => routeValue U r (U.outputPorts j))) := by
    simpa only [List.finRange, List.map_ofFn, Function.comp_def, id_eq] using ho
  exact (hw.pair (hg.pair (hi.pair hf))).pair (fp_inputs.pair ho')

end AmplitudeNorm.ResourceNetworkMachine
