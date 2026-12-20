import AmplitudeNorm.ResourceNetworkCompose
import AmplitudeNorm.LiveWireNetwork
import AmplitudeNorm.CountingCircuitWrapperMachine
import Mathlib.Data.List.NodupEquivFin

/-! Constructive, polynomial-time live-wire placement. Selected wires come
first, and unused live wires follow in ascending order. No permutation oracle,
SWAP gate, or arbitrary noncomputable routing table is assumed. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.ResourceNetworkMachine
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open RelationalOracle MonomialMachineLists CircuitTensor

private theorem range_map_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp

/-- Add a runtime unary number of bypass wires, physically emitting every
boundary bit and address. -/
theorem fp_tensorIdentityVariable : FP (BitEncoding.unaryNat.prod codec) codec
    (fun q => tensorIdentity q.1 q.2) := by
  have hn := fp_fst BitEncoding.unaryNat codec
  have hr := fp_snd BitEncoding.unaryNat codec
  have hb := hn.comp CountingCircuitWrapperMachine.fp_zeroBits
  have hnb := hn.comp UnaryNatConversionMachine.fp_conversion
  have hwidth := hr.comp fp_width
  have haddr := ListContextMachines.fp_mapWithContext BitEncoding.nat BitEncoding.nat
    BitEncoding.nat (fun q => q.1+q.2) BinaryArithmetic.fp_addition
  have hfs := (hwidth.pair (hn.comp CountingCircuitWrapperMachine.fp_ascendingRange)).comp haddr
  have hf : FP (BitEncoding.unaryNat.prod codec) BitEncoding.nat.list
      (fun q => List.ofFn (fun i : Fin q.1 => width q.2+i.val)) :=
    hfs.congr (fun q => range_map_eq_ofFn q.1 (fun i => width q.2+i))
  have hi := ((hr.comp fp_initial).pair hb).comp (ListMutationMachines.fp_append BitEncoding.bool)
  have ho := ((hr.comp fp_final).pair hb).comp (ListMutationMachines.fp_append BitEncoding.bool)
  have hip := ((hr.comp fp_inputs).pair hf).comp (ListMutationMachines.fp_append BitEncoding.nat)
  have hop := ((hr.comp fp_outputs).pair hf).comp (ListMutationMachines.fp_append BitEncoding.nat)
  exact (((hwidth.pair hnb).comp BinaryArithmetic.fp_addition).pair
    ((hr.comp fp_gates).pair (hi.pair ho))).pair (hip.pair hop)

/-- Convert a forward wire ordering into actual physical boundary ports. -/
def reorderPorts (ports order : List ℕ) : List ℕ :=
  (List.range order.length).map (fun i => lookup ports (inverseIndex order i) 0)

theorem fp_reorderPorts : FP (BitEncoding.nat.list.prod BitEncoding.nat.list) BitEncoding.nat.list
    (fun q => reorderPorts q.1 q.2) := by
  let ec := BitEncoding.nat.list.prod BitEncoding.nat.list
  have hc := fp_fst ec BitEncoding.nat
  have hi := fp_snd ec BitEncoding.nat
  have hp := hc.comp (fp_fst _ _)
  have ho := hc.comp (fp_snd _ _)
  have hj := (ho.pair hi).comp fp_inverseIndex
  have hv := (hp.pair hj).comp (fp_lookup BitEncoding.nat 0)
  have hr := ((fp_snd BitEncoding.nat.list BitEncoding.nat.list).comp
    (ListUnaryLengthMachine.fp_length BitEncoding.nat)).comp CountingCircuitWrapperMachine.fp_ascendingRange
  exact ((fp_id ec).pair hr).comp (ListContextMachines.fp_mapWithContext ec
    BitEncoding.nat BitEncoding.nat _ hv)

theorem reorderPorts_ofFn {m w : ℕ} (e : Fin m ↪ Fin w) (σ : Equiv.Perm (Fin m)) :
    reorderPorts (List.ofFn (fun j => (e j).val)) (List.ofFn (fun j => (σ j).val)) =
      List.ofFn (fun j => (e (σ.symm j)).val) := by
  unfold reorderPorts
  rw [List.length_ofFn,range_map_eq_ofFn]
  congr 1
  funext j
  have hi := inverseIndex_ofFn σ.toEmbedding (σ.symm j)
  simp only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply] at hi
  rw [hi,lookup_ofFn]

def rewireRaw (r : Raw) (inputOrder outputOrder : List ℕ) : Raw :=
  (r.1,reorderPorts (inputs r) inputOrder,reorderPorts (outputs r) outputOrder)

theorem fp_rewireRaw : FP (codec.prod (BitEncoding.nat.list.prod BitEncoding.nat.list)) codec
    (fun q => rewireRaw q.1 q.2.1 q.2.2) := by
  have hr := fp_fst codec (BitEncoding.nat.list.prod BitEncoding.nat.list)
  have hp := fp_snd codec (BitEncoding.nat.list.prod BitEncoding.nat.list)
  have hi := hp.comp (fp_fst _ _)
  have ho := hp.comp (fp_snd _ _)
  have hir := ((hr.comp fp_inputs).pair hi).comp fp_reorderPorts
  have hor := ((hr.comp fp_outputs).pair ho).comp fp_reorderPorts
  exact (hr.comp (fp_fst _ _)).pair (hir.pair hor)

theorem rewireRaw_raw {G : Library} {m n : ℕ} (T : Gadget G m n)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    rewireRaw (raw T) (List.ofFn (fun j => (σ j).val)) (List.ofFn (fun j => (τ j).val)) =
      raw (LiveWireNetwork.reindex T σ τ) := by
  unfold rewireRaw
  change ((raw T).1,reorderPorts (List.ofFn (fun j => (T.inputPorts j).val)) _,
    reorderPorts (List.ofFn (fun j => (T.outputPorts j).val)) _) = _
  rw [reorderPorts_ofFn,reorderPorts_ofFn]
  rfl

/-- Concrete canonical ordering: selected ports, then the ascending complement. -/
def orderRaw (w : ℕ) (selected : List ℕ) : List ℕ :=
  selected ++ (List.range w).filter (fun i => decide (i ∉ selected))

theorem fp_orderRaw : FP (BitEncoding.unaryNat.prod BitEncoding.nat.list) BitEncoding.nat.list
    (fun q => orderRaw q.1 q.2) := by
  have ht : FP (BitEncoding.nat.list.prod BitEncoding.nat) BitEncoding.bool
      (fun q => decide (q.2 ∉ q.1)) := by
    apply (fp_memberNat.ite (fp_const _ _ false) (fp_const _ _ true)).congr
    intro q
    by_cases h : q.2 ∈ q.1 <;> simp [h]
  have hf := ListContextFilterMachines.fp_filterWithContext BitEncoding.nat.list BitEncoding.nat
    (fun q => decide (q.2 ∉ q.1)) ht
  have hs := fp_snd BitEncoding.unaryNat BitEncoding.nat.list
  have hr := (fp_fst BitEncoding.unaryNat BitEncoding.nat.list).comp CountingCircuitWrapperMachine.fp_ascendingRange
  exact (hs.pair ((hs.pair hr).comp hf)).comp (ListMutationMachines.fp_append BitEncoding.nat)

def orderedWires {m w : ℕ} (e : Fin m ↪ Fin w) : List (Fin w) :=
  List.ofFn e ++ (List.finRange w).filter (fun i => decide (i ∉ Set.range e))

theorem orderedWires_nodup {m w : ℕ} (e : Fin m ↪ Fin w) : (orderedWires e).Nodup := by
  classical
  apply List.nodup_append.mpr
  refine ⟨List.nodup_ofFn.mpr e.injective, (List.nodup_finRange w).filter _, ?_⟩
  intro a ha b hb hab
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  have hb' := (List.mem_filter.mp hb).2
  have hn : b ∉ Set.range e := of_decide_eq_true hb'
  exact hn ⟨j,hab⟩

theorem mem_orderedWires {m w : ℕ} (e : Fin m ↪ Fin w) (i : Fin w) : i ∈ orderedWires e := by
  classical
  by_cases h : i ∈ Set.range e
  · apply List.mem_append_left
    exact List.mem_ofFn.mpr h
  · apply List.mem_append_right
    exact List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true h⟩

def orderEquiv {m w : ℕ} (e : Fin m ↪ Fin w) : Fin (orderedWires e).length ≃ Fin w :=
  List.Nodup.getEquivOfForallMemList (orderedWires e) (orderedWires_nodup e) (mem_orderedWires e)

theorem orderedWires_length {m w : ℕ} (e : Fin m ↪ Fin w) : (orderedWires e).length = w := by
  simpa using Fintype.card_congr (orderEquiv e)

def canonicalOrder {m w : ℕ} (e : Fin m ↪ Fin w) : Equiv.Perm (Fin w) :=
  (finCongr (orderedWires_length e).symm).trans (orderEquiv e)

theorem canonicalOrder_apply {m w : ℕ} (e : Fin m ↪ Fin w) (j : Fin w) :
    canonicalOrder e j = (orderedWires e)[j.val]'(by rw [orderedWires_length]; exact j.isLt) := rfl

theorem canonicalOrder_selected {m k : ℕ} (e : Fin m ↪ Fin (m+k)) (j : Fin m) :
    canonicalOrder e (left m k j) = e j := by
  rw [canonicalOrder_apply]
  change (List.ofFn e ++ _)[j.val]'_ = e j
  rw [List.getElem_append_left (by simp),List.getElem_ofFn]

private theorem finRange_vals (w : ℕ) : (List.finRange w).map Fin.val = List.range w := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp

theorem orderedWires_raw {m w : ℕ} (e : Fin m ↪ Fin w) :
    (orderedWires e).map Fin.val = orderRaw w (List.ofFn (fun j => (e j).val)) := by
  have hm (i : Fin w) : i.val ∈ List.ofFn (fun j => (e j).val) ↔ i ∈ Set.range e := by
    simp only [List.mem_ofFn]
    constructor
    · rintro ⟨j,hj⟩; exact ⟨j,Fin.ext hj⟩
    · rintro ⟨j,hj⟩; exact ⟨j,congrArg Fin.val hj⟩
  unfold orderedWires orderRaw
  rw [List.map_append,List.map_ofFn,← finRange_vals w,List.filter_map]
  congr 1
  congr 1
  congr 1
  funext i
  simp only [Function.comp_apply, hm]

theorem canonicalOrder_raw {m w : ℕ} (e : Fin m ↪ Fin w) :
    List.ofFn (fun j => (canonicalOrder e j).val) = orderRaw w (List.ofFn (fun j => (e j).val)) := by
  rw [← orderedWires_raw]
  apply List.ext_getElem
  · simp [orderedWires_length]
  · intro i hi hi'
    simp only [List.getElem_ofFn,List.getElem_map,canonicalOrder_apply]

/-- Actual placement with a canonical computable bypass ordering. -/
def place {G : Library} {m n k : ℕ} (T : Gadget G m n)
    (input : Fin m ↪ Fin (m+k)) (output : Fin n ↪ Fin (n+k)) : Gadget G (m+k) (n+k) :=
  LiveWireNetwork.reindex (GadgetTensor.tensor T (PhysicalCompilerWord.identity G k))
    (canonicalOrder input) (canonicalOrder output)

/-- Local semantics and unchanged bypass bits for the actual chosen ordering. -/
theorem place_matrix {G : Library} {m n k : ℕ} (T : Gadget G m n)
    (input : Fin m ↪ Fin (m+k)) (output : Fin n ↪ Fin (n+k)) (x : Bits (m+k)) (y : Bits (n+k)) :
    (place T input output).matrix y x = T.matrix (y ∘ output) (x ∘ input) *
      (1 : QMatrix k) (y ∘ canonicalOrder output ∘ right n k)
        (x ∘ canonicalOrder input ∘ right m k) := by
  rw [place,LiveWireNetwork.reindex_matrix,GadgetTensor.tensor_matrix,
    PhysicalCompilerWord.identity_matrix]
  change T.matrix ((y ∘ canonicalOrder output) ∘ left n k)
    ((x ∘ canonicalOrder input) ∘ left m k) * _ = _
  have hi : (x ∘ canonicalOrder input) ∘ left m k = x ∘ input := by
    funext j
    simp only [Function.comp_apply,canonicalOrder_selected]
  have ho : (y ∘ canonicalOrder output) ∘ left n k = y ∘ output := by
    funext j
    simp only [Function.comp_apply,canonicalOrder_selected]
  rw [hi,ho]
  rfl

/-- Serialized placement, including a runtime number of bypass wires. -/
def placeRaw (k : ℕ) (r : Raw) (input output : List ℕ) : Raw :=
  rewireRaw (tensorIdentity k r) (orderRaw ((inputs r).length+k) input)
    (orderRaw ((outputs r).length+k) output)

abbrev placementInput := BitEncoding.unaryNat.prod
  (codec.prod (BitEncoding.nat.list.prod BitEncoding.nat.list))

/-- Every placement component is emitted by a genuine finite machine. -/
theorem fp_placeRaw : FP placementInput codec
    (fun q => placeRaw q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have hk := fp_fst BitEncoding.unaryNat (codec.prod (BitEncoding.nat.list.prod BitEncoding.nat.list))
  have hc := fp_snd BitEncoding.unaryNat (codec.prod (BitEncoding.nat.list.prod BitEncoding.nat.list))
  have hr := hc.comp (fp_fst codec (BitEncoding.nat.list.prod BitEncoding.nat.list))
  have hs := hc.comp (fp_snd codec (BitEncoding.nat.list.prod BitEncoding.nat.list))
  have hi := hs.comp (fp_fst _ _)
  have ho := hs.comp (fp_snd _ _)
  have hin := (hr.comp fp_inputs).comp (ListUnaryLengthMachine.fp_length BitEncoding.nat)
  have hon := (hr.comp fp_outputs).comp (ListUnaryLengthMachine.fp_length BitEncoding.nat)
  have hiw := (hin.pair hk).comp UnaryPolynomialMachines.fp_add
  have how := (hon.pair hk).comp UnaryPolynomialMachines.fp_add
  have hio := (hiw.pair hi).comp fp_orderRaw
  have hoo := (how.pair ho).comp fp_orderRaw
  exact (((hk.pair hr).comp fp_tensorIdentityVariable).pair (hio.pair hoo)).comp fp_rewireRaw

theorem placeRaw_raw {G : Library} {m n k : ℕ} (T : Gadget G m n)
    (input : Fin m ↪ Fin (m+k)) (output : Fin n ↪ Fin (n+k)) :
    placeRaw k (raw T) (List.ofFn (fun j => (input j).val)) (List.ofFn (fun j => (output j).val)) =
      raw (place T input output) := by
  unfold placeRaw
  have hi : (inputs (raw T)).length=m := by simp [inputs,raw]
  have ho : (outputs (raw T)).length=n := by simp [outputs,raw]
  rw [hi,ho,tensorIdentity_raw,← canonicalOrder_raw input,← canonicalOrder_raw output,rewireRaw_raw]
  rfl

end AmplitudeNorm.ResourceNetworkMachine
