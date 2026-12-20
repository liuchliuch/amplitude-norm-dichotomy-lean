import AmplitudeNorm.ResourceNetworkPlacedBatch

/-! Actual whole-reference-circuit substitution on interleaved dual rails.
The compiler consumes the existing reference `circuitCodec`, dispatches a fixed
finite family of local physical compilers, routes every occurrence, initializes
and postselects all bits, and emits a valid original-library query in genuine FP. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.ResourceNetworkMachine
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open RelationalOracle MonomialMachineLists

/-- Interleaved dual rail, in the same [b,!b] convention as resource extraction. -/
def doubleBits {n : ℕ} (x : Bits n) : Bits (2*n) := fun j =>
  if j.val%2=0 then x ⟨j.val/2,by omega⟩ else !(x ⟨j.val/2,by omega⟩)

def doubleBitList (xs : List Bool) : List Bool := xs.flatMap (fun b => [b,!b])
def doubleAddressList (xs : List ℕ) : List ℕ := xs.flatMap (fun i => [2*i,2*i+1])

def doublePorts {m n : ℕ} (e : Fin m ↪ Fin n) : Fin (2*m) ↪ Fin (2*n) where
  toFun j := ⟨2*(e ⟨j.val/2,by omega⟩).val+j.val%2,by
    have h := (e ⟨j.val/2,by omega⟩).isLt
    omega⟩
  inj' := by
    intro i j h
    have hv := congrArg Fin.val h
    have he : e ⟨i.val/2,by omega⟩ = e ⟨j.val/2,by omega⟩ := by
      apply Fin.ext
      dsimp only at hv
      omega
    have hq := congrArg Fin.val (e.injective he)
    apply Fin.ext
    dsimp only at hv hq
    omega

private theorem doublePorts_pair {m n : ℕ} (e : Fin m ↪ Fin n) (i : Fin m)
    (b : ℕ) (hb : b<2) :
    (doublePorts e ⟨2*i.val+b,by omega⟩).val = 2*(e i).val+b := by
  have hdiv : (2*i.val+b)/2=i.val := by omega
  have hmod : (2*i.val+b)%2=b := by omega
  simp [doublePorts,hdiv,hmod]

private theorem doubleBits_even {n : ℕ} (x : Bits n) (i : Fin n) :
    doubleBits x ⟨2*i.val,by omega⟩ = x i := by simp [doubleBits]

private theorem doubleBits_odd {n : ℕ} (x : Bits n) (i : Fin n) :
    doubleBits x ⟨2*i.val+1,by omega⟩ = !(x i) := by
  have hd : (2*i.val+1)/2=i.val := by omega
  have hm : (2*i.val+1)%2=1 := by omega
  simp [doubleBits,hd,hm]

theorem doubleBits_raw {n : ℕ} (x : Bits n) :
    doubleBitList (List.ofFn x) = List.ofFn (doubleBits x) := by
  rw [List.ofFn_mul']
  simp only [doubleBitList,List.flatMap,List.map_ofFn]
  congr 1
  congr 1
  funext i
  simp only [List.ofFn_succ,List.ofFn_zero]
  simp [doubleBits_even,doubleBits_odd]

theorem doublePorts_raw {m n : ℕ} (e : Fin m ↪ Fin n) :
    doubleAddressList (List.ofFn (fun j => (e j).val)) =
      List.ofFn (fun j => (doublePorts e j).val) := by
  rw [List.ofFn_mul']
  simp only [doubleAddressList,List.flatMap,List.map_ofFn]
  congr 1
  congr 1
  funext i
  simp only [List.ofFn_succ,List.ofFn_zero]
  simp [doublePorts_pair]
  exact (doublePorts_pair e i 0 (by omega)).symm

theorem fp_doubleBitList : FP BitEncoding.bool.list BitEncoding.bool.list doubleBitList := by
  have hn : FP BitEncoding.bool BitEncoding.bool Bool.not :=
    ((fp_id BitEncoding.bool).pair (fp_id BitEncoding.bool)).comp (fp_bool_gate (fun q => !q.1))
  have h := CountingCompilerPrimitives.fp_literalList BitEncoding.bool BitEncoding.bool
    [id,Bool.not] (by
      intro f hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl
      · exact fp_id _
      · exact hn)
  exact ((ListMapMachines.fp_map BitEncoding.bool BitEncoding.bool.list
    (fun b => [b,!b]) h).comp (ListFlattenMachines.fp_flatten BitEncoding.bool))

theorem fp_doubleAddressList : FP BitEncoding.nat.list BitEncoding.nat.list doubleAddressList := by
  have hd := ((fp_const BitEncoding.nat BitEncoding.nat 2).pair (fp_id _)).comp BinaryArithmetic.fp_multiplication
  have hs := (hd.pair (fp_const _ _ 1)).comp BinaryArithmetic.fp_addition
  have h := CountingCompilerPrimitives.fp_literalList BitEncoding.nat BitEncoding.nat
    [fun i => 2*i,fun i => 2*i+1] (by
      intro f hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl
      · exact hd
      · exact hs)
  exact ((ListMapMachines.fp_map BitEncoding.nat BitEncoding.nat.list
    (fun i => [2*i,2*i+1]) h).comp (ListFlattenMachines.fp_flatten BitEncoding.nat))

/-- Per-reference-gate physical compilers. These are local finite resources,
not a whole-circuit simulation certificate. Block construction supplies them. -/
structure GateFamily (G H : Library) where
  physical : (g : Fin H.gateCount) → ℕ → Gadget G (2*H.arity g) (2*H.arity g)
  physical_fp : ∀g, FP BitEncoding.unaryNat codec (fun d => raw (physical g d))

def GateFamily.select {G H : Library} (R : GateFamily G H) :
    List (Fin H.gateCount) → ℕ → ℕ → Raw
  | [], _, _ => raw (PhysicalCompilerWord.identity G 0)
  | g::gs, d, tag => if tag=g.val then raw (R.physical g d) else R.select gs d tag

theorem GateFamily.fp_select {G H : Library} (R : GateFamily G H) (gs : List (Fin H.gateCount)) :
    FP (BitEncoding.unaryNat.prod BitEncoding.nat) codec (fun q => R.select gs q.1 q.2) := by
  have hd := fp_fst BitEncoding.unaryNat BitEncoding.nat
  have ht := fp_snd BitEncoding.unaryNat BitEncoding.nat
  induction gs with
  | nil => exact fp_const _ _ _
  | cons g gs ih =>
    have he := (ht.pair (fp_const _ _ g.val)).comp NatListSumMachines.fp_equal
    exact he.ite (hd.comp (R.physical_fp g)) ih

theorem GateFamily.select_present {G H : Library} (R : GateFamily G H)
    (gs : List (Fin H.gateCount)) (g : Fin H.gateCount) (hg : g∈gs) (d : ℕ) :
    R.select gs d g.val=raw (R.physical g d) := by
  induction gs with
  | nil => simp at hg
  | cons j gs ih =>
    by_cases h : g=j
    · subst j; simp [GateFamily.select]
    · have hv : g.val≠j.val := fun he => h (Fin.ext he)
      simp only [GateFamily.select,ite_eq_right hv]
      exact ih ((List.mem_cons.mp hg).resolve_left h)

def GateFamily.rawBlock {G H : Library} (R : GateFamily G H) (d : ℕ) (g : RawGate) : Raw×List ℕ :=
  (R.select (List.finRange H.gateCount) d g.1,doubleAddressList g.2)

theorem GateFamily.fp_rawBlock {G H : Library} (R : GateFamily G H) :
    FP (BitEncoding.unaryNat.prod rawGateCodec) blockCodec (fun q => R.rawBlock q.1 q.2) := by
  have hd := fp_fst BitEncoding.unaryNat rawGateCodec
  have hg := fp_snd BitEncoding.unaryNat rawGateCodec
  have ht := hg.comp (fp_fst _ _)
  have hw := hg.comp (fp_snd _ _)
  exact ((hd.pair ht).comp (R.fp_select (List.finRange H.gateCount))).pair (hw.comp fp_doubleAddressList)

def GateFamily.blocks {G H : Library} (R : GateFamily G H) (d : ℕ) (I : Instance H) :
    List (Gadget G (2*I.width) (2*I.width)) :=
  I.circuit.map (fun g => placeOn (R.physical g.gate d) (doublePorts g.wires))

def GateFamily.rawQuery {G H : Library} (R : GateFamily G H) (d : ℕ) (r : RawInstance) : List Raw :=
  wrapRaw (doubleBitList r.2.2.1) (doubleBitList r.2.2.2)
    (placedBatch (2*r.2.2.1.length) (r.2.1.map (R.rawBlock d)))

theorem GateFamily.rawQuery_codes {G H : Library} (R : GateFamily G H) (d : ℕ) (I : Instance H) :
    R.rawQuery d (instanceRaw I) = (closePlan (doubleBits I.input) (doubleBits I.output) (R.blocks d I)).codes := by
  rw [closePlan_codes]
  simp only [GateFamily.rawQuery,instanceRaw,List.length_ofFn,doubleBits_raw]
  congr 1
  simp only [placedBatch,GateFamily.blocks,List.map_map,Function.comp_def]
  congr 1
  funext g
  simp only [GateFamily.rawBlock,gateRaw,GateFamily.select_present R _ g.gate (List.mem_finRange _) d,
    doublePorts_raw]
  exact placeOnRaw_raw (R.physical g.gate d) (doublePorts g.wires)

theorem GateFamily.fp_rawQuery {G H : Library} (R : GateFamily G H) :
    FP (BitEncoding.unaryNat.prod rawInstanceCodec) codec.list (fun q => R.rawQuery q.1 q.2) := by
  have hd := fp_fst BitEncoding.unaryNat rawInstanceCodec
  have hr := fp_snd BitEncoding.unaryNat rawInstanceCodec
  have ht := hr.comp (fp_snd _ _)
  have hg := ht.comp (fp_fst _ _)
  have hb := ht.comp (fp_snd _ _)
  have hx := hb.comp (fp_fst _ _)
  have hy := hb.comp (fp_snd _ _)
  have hw := hx.comp (ListUnaryLengthMachine.fp_length BitEncoding.bool)
  have hwidth := (hw.pair hw).comp UnaryPolynomialMachines.fp_add
  have hblocks := (hd.pair hg).comp (ListContextMachines.fp_mapWithContext BitEncoding.unaryNat
    rawGateCodec blockCodec _ R.fp_rawBlock)
  have hp := (hwidth.pair hblocks).comp fp_placedBatch
  have h := ((hx.comp fp_doubleBitList).pair ((hy.comp fp_doubleBitList).pair hp)).comp fp_wrapRaw
  exact h.congr (fun q => by simp only [GateFamily.rawQuery,Nat.two_mul,Function.comp_def])

def GateFamily.closedQuery {G H : Library} (R : GateFamily G H) (q : ℕ×Instance H) : ClosedCodes G :=
  ⟨R.rawQuery q.1 (instanceRaw q.2),_,(R.rawQuery_codes q.1 q.2).symm⟩

theorem GateFamily.fp_closedQuery {G H : Library} (R : GateFamily G H) :
    FP (BitEncoding.unaryNat.prod (circuitCodec H)) (closedCodec G) R.closedQuery := by
  have hv : FP (circuitCodec H) rawInstanceCodec instanceRaw := fp_code_view _ _ _ (fun _ => rfl)
  have hd := fp_fst BitEncoding.unaryNat (circuitCodec H)
  have hi := (fp_snd BitEncoding.unaryNat (circuitCodec H)).comp hv
  exact ((hd.pair hi).comp R.fp_rawQuery).transportOutput (fun _ => rfl)

/-- The final query is one actual original-library circuit, with all local
private ancillas and postselections included in its ordinary code. -/
def GateFamily.query {G H : Library} (R : GateFamily G H) (q : ℕ×Instance H) : Instance G :=
  assembledInstance G (R.closedQuery q)

/-- Full variable reference-circuit compilation is genuine FP. Its only
runtime premises are the finitely many concrete local gadget compilers. -/
theorem GateFamily.fp_query {G H : Library} (R : GateFamily G H) :
    FP (BitEncoding.unaryNat.prod (circuitCodec H)) (circuitCodec G) R.query :=
  R.fp_closedQuery.comp (fp_assembledInstance G)

end AmplitudeNorm.ResourceNetworkMachine
