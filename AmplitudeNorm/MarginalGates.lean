import AmplitudeNorm.Marginal
import AmplitudeNorm.ResourceNetworkCompose
import PlanarHom.ListReverseMachines

/-!
# Computing the gate list of the marginal query

Each tag is translated by a fixed table. The forward block retains the
original wire numbers. The adjoint block reverses the order and moves
each measured port to the second block of wires.
-/

noncomputable section
namespace AmplitudeNorm.Marginal
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open CircuitTensor RelationalOracle MonomialMachineLists

variable {G : Library} {n : ℕ}

private def tags (G : Library) (d : Bool) : List ℕ :=
  List.ofFn (fun g : Fin G.gateCount => ((DaggerLibrary.decode G).symm (g, d)).val)

private def forward (G : Library) (g : RawGate) : RawGate :=
  (lookup (tags G false) g.1 0, g.2)

private def routedWire (width : ℕ) (S : List ℕ) (j : ℕ) : ℕ :=
  if j ∈ S then width + j else j

private def backward (G : Library) (width : ℕ) (S : List ℕ) (g : RawGate) : RawGate :=
  (lookup (tags G true) g.1 0, g.2.map (routedWire width S))

private theorem raw_placedAt {m : ℕ} (e : Fin n ↪ Fin m)
    (k : Fin (Fintype.card (DaggerLibrary.Index G))) (i : DaggerLibrary.Index G)
    (h : DaggerLibrary.decode G k = i) (w : Fin (G.arity i.1) ↪ Fin n) :
    gateRaw (embedGate e (DaggerLibrary.placedAt k i h w)) =
      (k.val, List.ofFn (fun j => (e (w j)).val)) := by
  cases h
  rfl

private theorem unsigned_placedAt
    (k : Fin (Fintype.card (DaggerLibrary.Index G))) (i : DaggerLibrary.Index G)
    (h : DaggerLibrary.decode G k = i) (w : Fin (G.arity i.1) ↪ Fin n) :
    DaggerLibrary.unsigned (DaggerLibrary.placedAt k i h w) = ⟨i.1, w⟩ := by
  cases h
  rfl

private theorem flip_forward (p : PlacedGate G n) :
    DaggerLibrary.flipPlaced (DaggerLibrary.placed p false) =
      DaggerLibrary.placed p true := by
  have hu : DaggerLibrary.unsigned (DaggerLibrary.placed p false) = p :=
    unsigned_placedAt _ _ _ _
  have hd : DaggerLibrary.decode G (DaggerLibrary.placed p false).gate = (p.gate, false) :=
    (DaggerLibrary.decode G).apply_symm_apply _
  rw [DaggerLibrary.flipPlaced, hu, hd]
  rfl

private theorem reversed (C : Circuit G n) :
    DaggerLibrary.daggerCircuit (DaggerLibrary.embedCircuit C) =
      (C.map (fun p => DaggerLibrary.placed p true)).reverse := by
  induction C with
  | nil => rfl
  | cons p ps ih =>
    change DaggerLibrary.daggerCircuit (DaggerLibrary.embedCircuit ps) ++
      [DaggerLibrary.flipPlaced (DaggerLibrary.placed p false)] = _
    rw [ih, flip_forward, List.map_cons, List.reverse_cons]

private theorem raw_forward (p : PlacedGate G n) :
    gateRaw (embedGate (left n n) (DaggerLibrary.placed p false)) =
      forward G (gateRaw p) := by
  rw [DaggerLibrary.placed, raw_placedAt, forward, tags, gateRaw, lookup_ofFn]
  rfl

private theorem raw_backward (S : List ℕ) (p : PlacedGate G n) :
    gateRaw (embedGate (route n S) (DaggerLibrary.placed p true)) =
      backward G n S (gateRaw p) := by
  rw [DaggerLibrary.placed, raw_placedAt, backward, tags, gateRaw, lookup_ofFn, List.map_ofFn]
  congr 2
  funext j
  change (if (p.wires j).val ∈ S then right n n (p.wires j) else left n n (p.wires j)).val =
    routedWire n S (p.wires j).val
  unfold routedWire
  split <;> rfl

private theorem query_gates (i : Instance G) (S : List ℕ) :
    (query i S).circuit.map gateRaw =
      (i.circuit.map gateRaw).map (forward G) ++
        ((i.circuit.map gateRaw).map (backward G i.width S)).reverse := by
  dsimp only [query]
  rw [reversed]
  simp only [DaggerLibrary.embedCircuit, embed, List.map_append, List.map_reverse,
    List.map_map, Function.comp_def, raw_forward, raw_backward]

private theorem fp_tag (G : Library) (d : Bool) :
    FP rawGateCodec BitEncoding.nat (fun g => lookup (tags G d) g.1 0) :=
  ((fp_const rawGateCodec BitEncoding.nat.list (tags G d)).pair
      (fp_fst BitEncoding.nat BitEncoding.nat.list)).comp (fp_lookup BitEncoding.nat 0)

private def routeCodec := BitEncoding.nat.prod BitEncoding.nat.list

private theorem fp_routedWire :
    FP (routeCodec.prod BitEncoding.nat) BitEncoding.nat
      (fun p => routedWire p.1.1 p.1.2 p.2) := by
  have c := fp_fst routeCodec BitEncoding.nat
  have n := c.comp (fp_fst BitEncoding.nat BitEncoding.nat.list)
  have s := c.comp (fp_snd BitEncoding.nat BitEncoding.nat.list)
  have j := fp_snd routeCodec BitEncoding.nat
  have measured := (s.pair j).comp ResourceNetworkMachine.fp_memberNat
  exact measured.ite ((n.pair j).comp BinaryArithmetic.fp_addition) j

private theorem fp_backward (G : Library) :
    FP (routeCodec.prod rawGateCodec) rawGateCodec (fun p => backward G p.1.1 p.1.2 p.2) := by
  have c := fp_fst routeCodec rawGateCodec
  have g := fp_snd routeCodec rawGateCodec
  have wires := g.comp (fp_snd BitEncoding.nat BitEncoding.nat.list)
  exact (g.comp (fp_tag G true)).pair ((c.pair wires).comp
    (ListContextMachines.fp_mapWithContext routeCodec BitEncoding.nat BitEncoding.nat _
      fp_routedWire))

/-- Both blocks of the marginal query can be written in polynomial time
using the circuit and the explicit list of measured wire numbers. -/
theorem fp_queryGates (G : Library) :
    FP (codec G) rawGateCodec.list (fun p => (query p.1 p.2).circuit.map gateRaw) := by
  let ends := BitEncoding.bool.list.prod BitEncoding.bool.list
  have raw := (fp_fst (circuitCodec G) BitEncoding.nat.list).comp
    (fp_code_view (circuitCodec G) rawInstanceCodec instanceRaw (fun _ => rfl))
  have width := raw.comp (fp_fst BitEncoding.nat (rawGateCodec.list.prod ends))
  have subset := fp_snd (circuitCodec G) BitEncoding.nat.list
  have gates := (raw.comp (fp_snd BitEncoding.nat (rawGateCodec.list.prod ends))).comp
    (fp_fst rawGateCodec.list ends)
  have front := gates.comp (ListMapMachines.fp_map rawGateCodec rawGateCodec (forward G)
    ((fp_tag G false).pair (fp_snd BitEncoding.nat BitEncoding.nat.list)))
  have back := ((width.pair subset).pair gates).comp
    (ListContextMachines.fp_mapWithContext routeCodec rawGateCodec rawGateCodec _ (fp_backward G))
  have rev := back.comp (ListReverseMachines.fp_reverse rawGateCodec)
  exact ((front.pair rev).comp (ListMutationMachines.fp_append rawGateCodec)).congr
    (fun p => (query_gates p.1 p.2).symm)

end AmplitudeNorm.Marginal
end
