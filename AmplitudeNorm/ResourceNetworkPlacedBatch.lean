import AmplitudeNorm.ResourceNetworkRouting
import AmplitudeNorm.ResourceNetworkAssembly
import PlanarHom.ListDropMachines

/-! Actual variable-width placement and closed computational boundary wrapping
for a runtime batch of square physical resources. -/
noncomputable section
namespace AmplitudeNorm.ResourceNetworkMachine
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open RelationalOracle CircuitTensor

/-- Boundary casts preserve literal physical code; they add no gate. -/
def castGadget {G : Library} {m n a b : ℕ} (T : Gadget G m n) (hm : m=a) (hn : n=b) : Gadget G a b :=
  hm ▸ hn ▸ T

theorem castGadget_raw {G : Library} {m n a b : ℕ} (T : Gadget G m n) (hm : m=a) (hn : n=b) :
    raw (castGadget T hm hn) = raw T := by
  subst a; subst b; rfl

def spareCount (w : ℕ) (selected : List ℕ) : ℕ :=
  ((List.range w).filter (fun i => decide (i ∉ selected))).length

theorem fp_spareCount : FP (BitEncoding.unaryNat.prod BitEncoding.nat.list) BitEncoding.unaryNat
    (fun q => spareCount q.1 q.2) := by
  have hn := (fp_snd BitEncoding.unaryNat BitEncoding.nat.list).comp
    (ListCodecMachines.fp_length BitEncoding.nat)
  have hc := (hn.pair fp_orderRaw).comp (ListDropMachines.fp_drop BitEncoding.nat 0)
  have hl := hc.comp (ListUnaryLengthMachine.fp_length BitEncoding.nat)
  exact hl.congr (fun q => by simp [orderRaw,spareCount])

theorem spareCount_ports {m w : ℕ} (e : Fin m ↪ Fin w) :
    spareCount w (List.ofFn (fun j => (e j).val)) = w-m := by
  have h := congrArg List.length (canonicalOrder_raw e)
  simp only [List.length_ofFn,orderRaw,List.length_append] at h
  change w=m+spareCount w (List.ofFn (fun j => (e j).val)) at h
  omega

/-- Place a square resource on an arbitrary selected ordered live-wire list. -/
def placeOn {G : Library} {m w : ℕ} (T : Gadget G m m) (e : Fin m ↪ Fin w) : Gadget G w w :=
  let hm : m ≤ w := by simpa using Fintype.card_le_of_injective e e.injective
  let h : m+(w-m)=w := Nat.add_sub_of_le hm
  let e' : Fin m ↪ Fin (m+(w-m)) := e.trans (finCongr h.symm).toEmbedding
  castGadget (place T e' e') h h

def placeOnRaw (w : ℕ) (r : Raw) (selected : List ℕ) : Raw :=
  placeRaw (spareCount w selected) r selected selected

theorem fp_placeOnRaw : FP (BitEncoding.unaryNat.prod (codec.prod BitEncoding.nat.list)) codec
    (fun q => placeOnRaw q.1 q.2.1 q.2.2) := by
  have hw := fp_fst BitEncoding.unaryNat (codec.prod BitEncoding.nat.list)
  have hb := fp_snd BitEncoding.unaryNat (codec.prod BitEncoding.nat.list)
  have hr := hb.comp (fp_fst _ _)
  have hs := hb.comp (fp_snd _ _)
  have hk := (hw.pair hs).comp fp_spareCount
  exact (hk.pair (hr.pair (hs.pair hs))).comp fp_placeRaw

theorem placeOnRaw_raw {G : Library} {m w : ℕ} (T : Gadget G m m) (e : Fin m ↪ Fin w) :
    placeOnRaw w (raw T) (List.ofFn (fun j => (e j).val)) = raw (placeOn T e) := by
  unfold placeOnRaw placeOn
  rw [castGadget_raw,spareCount_ports]
  have hm : m ≤ w := by simpa using Fintype.card_le_of_injective e e.injective
  have h : m+(w-m)=w := Nat.add_sub_of_le hm
  let e' : Fin m ↪ Fin (m+(w-m)) := e.trans (finCongr h.symm).toEmbedding
  have he : List.ofFn (fun j => (e' j).val) = List.ofFn (fun j => (e j).val) := rfl
  exact (placeRaw_raw T e' e').trans (by rfl)

abbrev blockCodec := codec.prod BitEncoding.nat.list

def placedBatch (w : ℕ) (blocks : List (Raw×List ℕ)) : List Raw :=
  blocks.map (fun b => placeOnRaw w b.1 b.2)

theorem fp_placedBatch : FP (BitEncoding.unaryNat.prod blockCodec.list) codec.list
    (fun q => placedBatch q.1 q.2) :=
  ListContextMachines.fp_mapWithContext BitEncoding.unaryNat blockCodec codec
    (fun q => placeOnRaw q.1 q.2.1 q.2.2) fp_placeOnRaw

def prepareRaw (bits : List Bool) : Raw :=
  ((bits.length,[],bits,bits),[],List.range bits.length)

def postselectRaw (bits : List Bool) : Raw :=
  ((bits.length,[],bits,bits),List.range bits.length,[])

theorem fp_prepareRaw : FP BitEncoding.bool.list codec prepareRaw := by
  have hl := ListCodecMachines.fp_length BitEncoding.bool
  have hr := (ListUnaryLengthMachine.fp_length BitEncoding.bool).comp CountingCircuitWrapperMachine.fp_ascendingRange
  exact (hl.pair ((fp_const _ rawGateCodec.list []).pair ((fp_id _).pair (fp_id _)))).pair
    ((fp_const _ BitEncoding.nat.list []).pair hr)

theorem fp_postselectRaw : FP BitEncoding.bool.list codec postselectRaw := by
  have hl := ListCodecMachines.fp_length BitEncoding.bool
  have hr := (ListUnaryLengthMachine.fp_length BitEncoding.bool).comp CountingCircuitWrapperMachine.fp_ascendingRange
  exact (hl.pair ((fp_const _ rawGateCodec.list []).pair ((fp_id _).pair (fp_id _)))).pair
    (hr.pair (fp_const _ BitEncoding.nat.list []))

private theorem ofFn_vals (w : ℕ) : List.ofFn (fun i : Fin w => i.val) = List.range w := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp

theorem prepareRaw_raw (G : Library) {n : ℕ} (x : Bits n) :
    prepareRaw (List.ofFn x) = raw (LiveWireNetwork.prepare G x) := by
  simp [prepareRaw,raw,LiveWireNetwork.prepare]
  exact (ofFn_vals n).symm

theorem postselectRaw_raw (G : Library) {n : ℕ} (x : Bits n) :
    postselectRaw (List.ofFn x) = raw (LiveWireNetwork.postselect G x) := by
  simp [postselectRaw,raw,LiveWireNetwork.postselect]
  exact (ofFn_vals n).symm

/-- Ordinary input/output computational strings close the entire routed batch. -/
def wrapRaw (x y : List Bool) (blocks : List Raw) : List Raw :=
  prepareRaw x :: (blocks ++ [postselectRaw y])

def wrapperCodec := BitEncoding.bool.list.prod (BitEncoding.bool.list.prod codec.list)

theorem fp_wrapRaw : FP wrapperCodec codec.list (fun q => wrapRaw q.1 q.2.1 q.2.2) := by
  have hx := fp_fst BitEncoding.bool.list (BitEncoding.bool.list.prod codec.list)
  have hr := fp_snd BitEncoding.bool.list (BitEncoding.bool.list.prod codec.list)
  have hy := hr.comp (fp_fst _ _)
  have hb := hr.comp (fp_snd _ _)
  have ht := ((hy.comp fp_postselectRaw).pair (fp_const _ codec.list [])).comp (ListMutationMachines.fp_cons codec)
  have htail := (hb.pair ht).comp (ListMutationMachines.fp_append codec)
  exact ((hx.comp fp_prepareRaw).pair htail).comp (ListMutationMachines.fp_cons codec)

/-- Every well-typed same-width block list gives a certified closed chain. -/
def closePlan {G : Library} {w : ℕ} (x y : Bits w) (blocks : List (Gadget G w w)) : Plan G 0 0 :=
  Plan.cons (LiveWireNetwork.prepare G x)
    (blocks.foldr Plan.cons (Plan.cons (LiveWireNetwork.postselect G y) (Plan.nil 0)))

theorem closePlan_codes {G : Library} {w : ℕ} (x y : Bits w) (blocks : List (Gadget G w w)) :
    (closePlan x y blocks).codes = wrapRaw (List.ofFn x) (List.ofFn y) (blocks.map raw) := by
  unfold closePlan wrapRaw
  rw [Plan.codes,← prepareRaw_raw]
  congr 1
  induction blocks with
  | nil => simp [Plan.codes]; exact (postselectRaw_raw G y).symm
  | cons T blocks ih => simpa [Plan.codes] using congrArg (List.cons (raw T)) ih

end AmplitudeNorm.ResourceNetworkMachine
