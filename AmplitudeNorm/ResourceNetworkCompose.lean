import AmplitudeNorm.ResourceNetworkExtraction
import PlanarHom.ListContextFilterMachines
import PlanarHom.ListDecompositionMachines

/-! Variable-arity composition of serialized actual gadgets. Routing and every
boundary bit are computed from the explicit port lists by real list machines. -/
noncomputable section
namespace AmplitudeNorm.ResourceNetworkMachine
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open RelationalOracle MonomialMachineLists CircuitTensor GadgetComposition

abbrev pairNatCodec := BitEncoding.nat.prod BitEncoding.nat

def inverseIndex (xs : List ℕ) (i : ℕ) : ℕ :=
  ((xs.zipIdx.filter (fun p => decide (p.1=i))).headD (0,0)).2

theorem fp_inverseIndex : FP (BitEncoding.nat.list.prod BitEncoding.nat) BitEncoding.nat
    (fun q => inverseIndex q.1 q.2) := by
  have hi := fp_fst BitEncoding.nat pairNatCodec
  have hx := (fp_snd BitEncoding.nat pairNatCodec).comp (fp_fst _ _)
  have hp := (hx.pair hi).comp NatListSumMachines.fp_equal
  have hf := ListContextFilterMachines.fp_filterWithContext BitEncoding.nat pairNatCodec
    (fun q => decide (q.2.1=q.1)) hp
  have hs := (fp_fst BitEncoding.nat.list BitEncoding.nat).comp (ListIndexMachines.fp_zipIdx BitEncoding.nat)
  have hj := fp_snd BitEncoding.nat.list BitEncoding.nat
  exact ((((hj.pair hs).comp hf).comp (ListDecompositionMachines.fp_headD pairNatCodec (0,0))).comp
    (fp_snd BitEncoding.nat BitEncoding.nat))

private theorem filter_head_eq {α : Type} (xs : List α) (p : α → Bool) (a d : α)
    (ha : a ∈ xs) (hp : p a = true) (hu : ∀ b ∈ xs, p b = true → b=a) :
    (xs.filter p).headD d = a := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    cases hb : p b with
    | true =>
      simp only [List.filter_cons, hb, ite_true, List.headD_cons]
      exact hu b (by simp) hb
    | false =>
      simp only [List.filter_cons, hb, Bool.false_eq_true, ite_false]
      apply ih
      · rcases List.mem_cons.mp ha with h | h
        · subst b; simp [hb] at hp
        · exact h
      · exact fun c hc => hu c (List.mem_cons_of_mem _ hc)

theorem inverseIndex_ofFn {n w : ℕ} (e : Fin n ↪ Fin w) (j : Fin n) :
    inverseIndex (List.ofFn (fun i => (e i).val)) (e j).val = j.val := by
  have h := filter_head_eq ((List.ofFn (fun i => (e i).val)).zipIdx)
    (fun p : ℕ×ℕ => decide (p.1=(e j).val)) ((e j).val,j.val) (0,0) ?_ (by simp) ?_
  · exact congrArg Prod.snd h
  · apply List.mem_iff_getElem.mpr
    refine ⟨j.val, by simp, ?_⟩
    simp
  · intro b hb ht
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hb
    have hn : i < n := by simpa using hi
    have hb' : ((e ⟨i,hn⟩).val,i) = b := by simpa using he
    have hval : (e ⟨i,hn⟩).val = (e j).val := by
      rw [← hb'] at ht
      simpa using ht
    have hj : (⟨i,hn⟩ : Fin n) = j := e.injective (Fin.ext hval)
    calc
      b = ((e ⟨i,hn⟩).val,i) := hb'.symm
      _ = ((e j).val,j.val) := by
        exact Prod.ext hval (congrArg Fin.val hj)

theorem fp_memberNat : FP (BitEncoding.nat.list.prod BitEncoding.nat) BitEncoding.bool
    (fun q => decide (q.2 ∈ q.1)) := by
  have h := ListPredicateMachines.fp_member BitEncoding.nat
    (fun q => decide (q.1=q.2)) NatListSumMachines.fp_equal
  have hs := (fp_snd BitEncoding.nat.list BitEncoding.nat).pair (fp_fst BitEncoding.nat.list BitEncoding.nat)
  apply (hs.comp h).congr
  intro q
  change q.1.any (fun a => decide (q.2=a)) = decide (q.2 ∈ q.1)
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,he⟩
    simpa only [he] using ha
  · intro h
    exact ⟨q.2,h,rfl⟩

abbrev PairRaw := Raw × Raw
def pairCodec : BitEncoding PairRaw := codec.prod codec

def routeRaw (r u : Raw) (i : ℕ) : ℕ :=
  if i ∈ inputs u then lookup (outputs r) (inverseIndex (inputs u) i) 0 else width r+i

theorem routeRaw_raw {G : Library} {m n p : ℕ}
    (T : Gadget G m n) (U : Gadget G n p) (i : Fin U.width) :
    routeRaw (raw T) (raw U) i.val = (route T.outputPorts U.inputPorts i).val := by
  classical
  have hm : i.val ∈ inputs (raw U) ↔ i ∈ Set.range U.inputPorts := by
    simp only [inputs,raw,List.mem_ofFn]
    constructor
    · rintro ⟨j,hj⟩; exact ⟨j,Fin.ext hj⟩
    · rintro ⟨j,hj⟩; exact ⟨j,congrArg Fin.val hj⟩
  by_cases h : i ∈ Set.range U.inputPorts
  · obtain ⟨j,rfl⟩ := h
    rw [routeRaw, ite_eq_left (hm.mpr ⟨j,rfl⟩)]
    simp only [inputs, outputs, raw, inverseIndex_ofFn, lookup_ofFn, route_on]
    rfl
  · rw [routeRaw, ite_eq_right (fun hi => h (hm.mp hi)), route_off _ _ _ h]
    rfl

theorem fp_routeRaw : FP (pairCodec.prod BitEncoding.nat) BitEncoding.nat
    (fun q => routeRaw q.1.1 q.1.2 q.2) := by
  have hp := fp_fst pairCodec BitEncoding.nat
  have hr := hp.comp (fp_fst codec codec)
  have hu := hp.comp (fp_snd codec codec)
  have hi := fp_snd pairCodec BitEncoding.nat
  have hips := hu.comp fp_inputs
  have hm := (hips.pair hi).comp fp_memberNat
  have hj := (hips.pair hi).comp fp_inverseIndex
  have hx := ((hr.comp fp_outputs).pair hj).comp (fp_lookup BitEncoding.nat 0)
  have hy := ((hr.comp fp_width).pair hi).comp BinaryArithmetic.fp_addition
  exact hm.ite hx hy

def routeGate (r u : Raw) (g : RawGate) : RawGate :=
  (g.1,g.2.map (routeRaw r u))

theorem fp_routeGate : FP (pairCodec.prod rawGateCodec) rawGateCodec
    (fun q => routeGate q.1.1 q.1.2 q.2) := by
  have hp := fp_fst pairCodec rawGateCodec
  have hg := fp_snd pairCodec rawGateCodec
  have ht := hg.comp (fp_fst BitEncoding.nat BitEncoding.nat.list)
  have hw := hg.comp (fp_snd BitEncoding.nat BitEncoding.nat.list)
  exact ht.pair ((hp.pair hw).comp (ListContextMachines.fp_mapWithContext pairCodec
    BitEncoding.nat BitEncoding.nat _ fp_routeRaw))

def finalLeft (r u : Raw) (b : Bool×ℕ) : Bool :=
  if b.2 ∈ outputs r then lookup (final u)
    (lookup (inputs u) (inverseIndex (outputs r) b.2) 0) false else b.1

def finalRight (u : Raw) (b : Bool×ℕ) : Bool :=
  if b.2 ∈ inputs u then lookup (initial u) b.2 false else b.1

theorem fp_finalLeft : FP (pairCodec.prod (BitEncoding.bool.prod BitEncoding.nat)) BitEncoding.bool
    (fun q => finalLeft q.1.1 q.1.2 q.2) := by
  have hp := fp_fst pairCodec (BitEncoding.bool.prod BitEncoding.nat)
  have hr := hp.comp (fp_fst codec codec)
  have hu := hp.comp (fp_snd codec codec)
  have hb := fp_snd pairCodec (BitEncoding.bool.prod BitEncoding.nat)
  have hv := hb.comp (fp_fst _ _)
  have hi := hb.comp (fp_snd _ _)
  have ho := hr.comp fp_outputs
  have ht := (ho.pair hi).comp fp_memberNat
  have hj := (ho.pair hi).comp fp_inverseIndex
  have hk := ((hu.comp fp_inputs).pair hj).comp (fp_lookup BitEncoding.nat 0)
  have hx := ((hu.comp fp_final).pair hk).comp (fp_lookup BitEncoding.bool false)
  exact ht.ite hx hv

theorem fp_finalRight : FP (codec.prod (BitEncoding.bool.prod BitEncoding.nat)) BitEncoding.bool
    (fun q => finalRight q.1 q.2) := by
  have hu := fp_fst codec (BitEncoding.bool.prod BitEncoding.nat)
  have hb := fp_snd codec (BitEncoding.bool.prod BitEncoding.nat)
  have hi := hb.comp (fp_snd _ _)
  have hv := hb.comp (fp_fst _ _)
  have ht := ((hu.comp fp_inputs).pair hi).comp fp_memberNat
  have hx := ((hu.comp fp_initial).pair hi).comp (fp_lookup BitEncoding.bool false)
  exact ht.ite hx hv

/-- General raw sequential assembly, with monotone allocation of a fresh
physical block per stage. Shared input wires route to the preceding outputs. -/
def composeRaw (r u : Raw) : Raw :=
  ((width r+width u, gates r++(gates u).map (routeGate r u), initial r++initial u,
    (final r).zipIdx.map (finalLeft r u) ++ (final u).zipIdx.map (finalRight u)),
    inputs r, (outputs u).map (routeRaw r u))

theorem fp_composeRaw : FP pairCodec codec (fun q => composeRaw q.1 q.2) := by
  have hr := fp_fst codec codec
  have hu := fp_snd codec codec
  have hw := ((hr.comp fp_width).pair (hu.comp fp_width)).comp BinaryArithmetic.fp_addition
  have hrg := ((fp_id pairCodec).pair (hu.comp fp_gates)).comp
    (ListContextMachines.fp_mapWithContext pairCodec rawGateCodec rawGateCodec _ fp_routeGate)
  have hg := ((hr.comp fp_gates).pair hrg).comp (ListMutationMachines.fp_append rawGateCodec)
  have hi := ((hr.comp fp_initial).pair (hu.comp fp_initial)).comp
    (ListMutationMachines.fp_append BitEncoding.bool)
  have hl := (hr.comp fp_final).comp (ListIndexMachines.fp_zipIdx BitEncoding.bool)
  have hl' := ((fp_id pairCodec).pair hl).comp (ListContextMachines.fp_mapWithContext pairCodec
    (BitEncoding.bool.prod BitEncoding.nat) BitEncoding.bool _ fp_finalLeft)
  have hu' := (hu.comp fp_final).comp (ListIndexMachines.fp_zipIdx BitEncoding.bool)
  have hu'' := (hu.pair hu').comp (ListContextMachines.fp_mapWithContext codec
    (BitEncoding.bool.prod BitEncoding.nat) BitEncoding.bool _ fp_finalRight)
  have hf := (hl'.pair hu'').comp (ListMutationMachines.fp_append BitEncoding.bool)
  have ho := ((fp_id pairCodec).pair (hu.comp fp_outputs)).comp
    (ListContextMachines.fp_mapWithContext pairCodec BitEncoding.nat BitEncoding.nat _ fp_routeRaw)
  exact (hw.pair (hg.pair (hi.pair hf))).pair ((hr.comp fp_inputs).pair ho)

private theorem map_zipIdx_ofFn {α β : Type} {n : ℕ} (f : Fin n → α) (g : α×ℕ → β) :
    (List.ofFn f).zipIdx.map g = List.ofFn (fun i => g (f i,i.val)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp

private theorem right_mem_route_iff {a b n : ℕ} (op : Fin n ↪ Fin a) (ip : Fin n ↪ Fin b)
    (i : Fin b) : right a b i ∈ Set.range (route op ip) ↔ i ∉ Set.range ip := by
  constructor
  · rintro ⟨j,hj⟩ hi
    by_cases hjp : j ∈ Set.range ip
    · obtain ⟨k,rfl⟩ := hjp
      rw [route_on] at hj
      exact Set.disjoint_left.mp (left_right_disjoint a b) ⟨op k,rfl⟩ ⟨i,hj.symm⟩
    · rw [route_off op ip j hjp] at hj
      exact hjp ((right a b).injective hj ▸ hi)
  · intro hi
    exact ⟨i,route_off op ip i hi⟩

private theorem finalLeft_raw {G : Library} {m n p : ℕ}
    (T : Gadget G m n) (U : Gadget G n p) (i : Fin T.width) :
    finalLeft (raw T) (raw U) (T.finalBits i,i.val) =
      (compose T U).finalBits (left T.width U.width i) := by
  classical
  change _ = fillPorts (route T.outputPorts U.inputPorts) (join T.finalBits U.initialBits)
    U.finalBits (left T.width U.width i)
  by_cases h : i ∈ Set.range T.outputPorts
  · obtain ⟨j,rfl⟩ := h
    have hm : (T.outputPorts j).val ∈ outputs (raw T) := by simp [outputs,raw]
    rw [finalLeft, ite_eq_left hm]
    simp only [outputs, inputs, final, raw, inverseIndex_ofFn, lookup_ofFn]
    rw [← route_on T.outputPorts U.inputPorts j, fillPorts_on_port]
  · have hm : i.val ∉ outputs (raw T) := by
      simp only [outputs,raw,List.mem_ofFn]
      rintro ⟨j,hj⟩
      exact h ⟨j,Fin.ext hj⟩
    have hn : left T.width U.width i ∉ Set.range (route T.outputPorts U.inputPorts) :=
      fun hh => h ((left_mem_route_iff _ _ _).mp hh)
    rw [finalLeft, ite_eq_right hm, fillPorts_off_port _ _ _ _ hn]
    simp [join,left]

private theorem finalRight_raw {G : Library} {m n p : ℕ}
    (T : Gadget G m n) (U : Gadget G n p) (i : Fin U.width) :
    finalRight (raw U) (U.finalBits i,i.val) =
      (compose T U).finalBits (right T.width U.width i) := by
  classical
  change _ = fillPorts (route T.outputPorts U.inputPorts) (join T.finalBits U.initialBits)
    U.finalBits (right T.width U.width i)
  by_cases h : i ∈ Set.range U.inputPorts
  · have hm : i.val ∈ inputs (raw U) := by
      obtain ⟨j,rfl⟩ := h
      simp [inputs,raw]
    have hn : right T.width U.width i ∉ Set.range (route T.outputPorts U.inputPorts) :=
      fun hh => (right_mem_route_iff _ _ _).mp hh h
    rw [finalRight, ite_eq_left hm]
    simp only [initial, raw, lookup_ofFn, fillPorts_off_port _ _ _ _ hn]
    simp [join,right]
  · have hm : i.val ∉ inputs (raw U) := by
      simp only [inputs,raw,List.mem_ofFn]
      rintro ⟨j,hj⟩
      exact h ⟨j,Fin.ext hj⟩
    rw [finalRight, ite_eq_right hm]
    rw [← route_off T.outputPorts U.inputPorts i h, fillPorts_on_port]

/-- Exact semantics of the general variable-arity compiler, including final
postselection on consumed and fresh wires. -/
theorem composeRaw_raw {G : Library} {m n p : ℕ} (T : Gadget G m n) (U : Gadget G n p) :
    composeRaw (raw T) (raw U) = raw (compose T U) := by
  have hg : (T.circuit.map gateRaw) ++ (U.circuit.map gateRaw).map (routeGate (raw T) (raw U)) =
      (compose T U).circuit.map gateRaw := by
    simp only [compose, CircuitTensor.embed, List.map_append, List.map_map]
    congr 1
    congr 1
    funext g
    simp only [Function.comp_apply, routeGate, gateRaw, List.map_ofFn, Function.comp_def,
      routeRaw_raw, embedGate]
    rfl
  have hf : (List.ofFn T.finalBits).zipIdx.map (finalLeft (raw T) (raw U)) ++
      (List.ofFn U.finalBits).zipIdx.map (finalRight (raw U)) = List.ofFn (compose T U).finalBits := by
    rw [map_zipIdx_ofFn, map_zipIdx_ofFn, ← List.ofFn_fin_append]
    congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      change finalLeft (raw T) (raw U) (T.finalBits j,j.val) = (compose T U).finalBits (left T.width U.width j)
      exact finalLeft_raw T U j
    · simp only [Fin.append_right]
      change finalRight (raw U) (U.finalBits j,j.val) = (compose T U).finalBits (right T.width U.width j)
      exact finalRight_raw T U j
  unfold composeRaw
  change ((T.width+U.width, T.circuit.map gateRaw ++ (U.circuit.map gateRaw).map (routeGate (raw T) (raw U)),
    List.ofFn T.initialBits++List.ofFn U.initialBits,
    (List.ofFn T.finalBits).zipIdx.map (finalLeft (raw T) (raw U)) ++
      (List.ofFn U.finalBits).zipIdx.map (finalRight (raw U))),
    List.ofFn (fun j => (T.inputPorts j).val),
    (List.ofFn (fun j => (U.outputPorts j).val)).map (routeRaw (raw T) (raw U))) = _
  rw [hg,hf]
  simp only [List.map_ofFn,Function.comp_def,routeRaw_raw]
  simp only [raw,compose,join,List.ofFn_fin_append]
  rfl

end AmplitudeNorm.ResourceNetworkMachine
