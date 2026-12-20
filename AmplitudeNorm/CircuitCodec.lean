import AmplitudeNorm.RelationalOracle

namespace AmplitudeNorm.RelationalOracle
open PlanarHom.Complexity (BitEncoding)

abbrev RawGate := ℕ × List ℕ
abbrev RawInstance := ℕ × List RawGate × List Bool × List Bool

def rawGateCodec : BitEncoding RawGate := BitEncoding.nat.prod (BitEncoding.list BitEncoding.nat)
def rawInstanceCodec : BitEncoding RawInstance :=
  BitEncoding.nat.prod (rawGateCodec.list.prod
    ((BitEncoding.list BitEncoding.bool).prod (BitEncoding.list BitEncoding.bool)))

def gateRaw {G : Library} {n : ℕ} (p : PlacedGate G n) : RawGate :=
  (p.gate.val, List.ofFn (fun i => (p.wires i).val))

def gateParse (G : Library) (n : ℕ) (r : RawGate) : Option (PlacedGate G n) :=
  if hg : r.1 < G.gateCount then
    let g : Fin G.gateCount := ⟨r.1, hg⟩
    if hl : r.2.length = G.arity g then
      let w := fun i : Fin (G.arity g) => r.2[i.val]'(by omega)
      if hw : ∀ i, w i < n then
        let f := fun i => (⟨w i, hw i⟩ : Fin n)
        if hi : Function.Injective f then some ⟨g, ⟨f, hi⟩⟩ else none
      else none
    else none
  else none

@[simp] theorem gateParse_raw {G : Library} {n : ℕ} (p : PlacedGate G n) :
    gateParse G n (gateRaw p) = some p := by
  rcases p with ⟨g, w⟩
  simp [gateParse, gateRaw, g.isLt, w.injective]

def instanceRaw {G : Library} (i : Instance G) : RawInstance :=
  (i.width, i.circuit.map gateRaw, List.ofFn i.input, List.ofFn i.output)

def instanceParse (G : Library) (r : RawInstance) : Option (Instance G) := do
  let circuit ← r.2.1.mapM (gateParse G r.1)
  if hx : r.2.2.1.length = r.1 then
    if hy : r.2.2.2.length = r.1 then
      return ⟨r.1, circuit, (fun j => r.2.2.1[j.val]'(by omega)),
        (fun j => r.2.2.2[j.val]'(by omega))⟩
    else none
  else none

@[simp] theorem gatesParse_raw {G : Library} {n : ℕ} (ps : Circuit G n) :
    (ps.map gateRaw).mapM (gateParse G n) = some ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [List.mapM_cons, ih]

@[simp] theorem instanceParse_raw {G : Library} (i : Instance G) :
    instanceParse G (instanceRaw i) = some i := by
  cases i
  simp only [instanceRaw, instanceParse, gatesParse_raw, List.length_ofFn]
  simp

/-- Explicit binary encoding with bounded indices and injective ordered placements
validated on decode. No enumeration of injections or physical matrices occurs. -/
def circuitCodec (G : Library) : BitEncoding (Instance G) where
  encode i := rawInstanceCodec.encode (instanceRaw i)
  decode s := (rawInstanceCodec.decode s).bind (instanceParse G)
  decode_encode i := by simp [rawInstanceCodec.decode_encode]

/-- Exact framing overhead, exposing dependence on the binary lengths of entries. -/
theorem list_code_length {α : Type} (e : BitEncoding α) (xs : List α) :
    (e.list.encode xs).length =
      2 * (BitEncoding.nat.encode xs.length).length + 1 +
      2 * (xs.map (fun x => (e.encode x).length)).sum + xs.length := by
  simp [BitEncoding.list, BitEncoding.frames_length, List.map_map, Function.comp_def]
  omega

def rawGateSize (r : RawGate) : ℕ :=
  2 * (BitEncoding.nat.encode r.1).length +
    (2 * (BitEncoding.nat.encode r.2.length).length + 1 +
    2 * (r.2.map (fun k => (BitEncoding.nat.encode k).length)).sum + r.2.length) + 1

theorem rawGate_code_length (r : RawGate) :
    (rawGateCodec.encode r).length = rawGateSize r := by
  simp only [rawGateCodec, BitEncoding.prod_length, list_code_length, rawGateSize]

/-- Quantitative size formula for the full physical encoding. Each gate uses
only its binary index and its explicit ordered wire list, never a permutation
rank or an exponentially enumerated table. -/
theorem circuit_code_length {G : Library} (i : Instance G) :
    ((circuitCodec G).encode i).length =
      2 * (BitEncoding.nat.encode i.width).length +
      (2 * (2 * (BitEncoding.nat.encode i.circuit.length).length + 1 +
        2 * (i.circuit.map (fun p => rawGateSize (gateRaw p))).sum + i.circuit.length) +
        (2 * ((BitEncoding.list BitEncoding.bool).encode (List.ofFn i.input)).length +
          ((BitEncoding.list BitEncoding.bool).encode (List.ofFn i.output)).length + 1) + 1) + 1 := by
  simp only [circuitCodec, rawInstanceCodec, instanceRaw, BitEncoding.prod_length,
    list_code_length, List.length_map, List.map_map, rawGate_code_length, Function.comp_def]

end AmplitudeNorm.RelationalOracle
