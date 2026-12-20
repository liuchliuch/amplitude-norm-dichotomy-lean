import AmplitudeNorm.MonomialMachineLists
import AmplitudeNorm.MonomialEvaluation

/-! A fixed local transition is applied to a variable-width bit vector using
explicit binary wire indices and a genuine dynamic list scan. -/
namespace AmplitudeNorm.MonomialMachinePlacement
open PlanarHom PlanarHom.Complexity
open PairProjectionMachines ArithmeticCircuitPrimitives MonomialMachineLists

/-- Only the local output pattern is compiled into the program. -/
def patchBit (spec : List (ℕ × Bool)) (wires : List ℕ) (p : Bool × ℕ) : Bool :=
  spec.foldr (fun a b => if p.2 = lookup wires a.1 0 then a.2 else b) p.1

def patch (spec : List (ℕ × Bool)) (wires : List ℕ) (xs : List Bool) : List Bool :=
  xs.zipIdx.map (patchBit spec wires)

theorem fp_patchBit (spec : List (ℕ × Bool)) :
    FP (BitEncoding.nat.list.prod (BitEncoding.bool.prod BitEncoding.nat))
      BitEncoding.bool (fun p => patchBit spec p.1 p.2) := by
  let e := BitEncoding.nat.list.prod (BitEncoding.bool.prod BitEncoding.nat)
  have hw := fp_fst BitEncoding.nat.list (BitEncoding.bool.prod BitEncoding.nat)
  have hp := fp_snd BitEncoding.nat.list (BitEncoding.bool.prod BitEncoding.nat)
  have hi := hp.comp (fp_snd BitEncoding.bool BitEncoding.nat)
  induction spec with
  | nil => exact hp.comp (fp_fst BitEncoding.bool BitEncoding.nat)
  | cons a spec ih =>
    have hj := (hw.pair (fp_const e BitEncoding.nat a.1)).comp (fp_lookup BitEncoding.nat 0)
    exact ((hi.pair hj).comp NatListSumMachines.fp_equal).ite
      (fp_const e BitEncoding.bool a.2) ih

theorem fp_patch (spec : List (ℕ × Bool)) :
    FP (BitEncoding.nat.list.prod BitEncoding.bool.list) BitEncoding.bool.list
      (fun p => patch spec p.1 p.2) := by
  have hw := fp_fst BitEncoding.nat.list BitEncoding.bool.list
  have hx := (fp_snd BitEncoding.nat.list BitEncoding.bool.list).comp
    (ListIndexMachines.fp_zipIdx BitEncoding.bool)
  exact (hw.pair hx).comp (ListContextMachines.fp_mapWithContext BitEncoding.nat.list
    (BitEncoding.bool.prod BitEncoding.nat) BitEncoding.bool
    (fun p => patchBit spec p.1 p.2) (fp_patchBit spec))

@[simp] theorem patch_length (spec : List (ℕ × Bool)) (wires : List ℕ) (xs : List Bool) :
    (patch spec wires xs).length = xs.length := by simp [patch]

theorem patchBit_no_match (spec : List (ℕ × Bool)) (wires : List ℕ) (p : Bool × ℕ)
    (h : ∀ a ∈ spec, p.2 ≠ lookup wires a.1 0) : patchBit spec wires p = p.1 := by
  induction spec with
  | nil => rfl
  | cons a spec ih =>
    simp only [patchBit,List.foldr_cons,ite_eq_right (h a (by simp))]
    exact ih (fun a ha => h a (by simp [ha]))

theorem patchBit_match (spec : List (ℕ × Bool)) (wires : List ℕ)
    (p : Bool × ℕ) (v : Bool)
    (hex : ∃ a ∈ spec, p.2 = lookup wires a.1 0)
    (hall : ∀ a ∈ spec, p.2 = lookup wires a.1 0 → a.2 = v) :
    patchBit spec wires p = v := by
  induction spec with
  | nil => simp at hex
  | cons a spec ih =>
    by_cases he : p.2 = lookup wires a.1 0
    · simp only [patchBit,List.foldr_cons,ite_eq_left he]
      exact hall a (by simp) he
    · simp only [patchBit,List.foldr_cons,ite_eq_right he]
      apply ih
      · rcases hex with ⟨b,hb,hb'⟩
        refine ⟨b, ?_, hb'⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · exact (he hb').elim
        · exact hb
      · exact fun b hb => hall b (by simp [hb])

/-- The ordered local output pattern has fixed size, independent of circuit width. -/
def pattern {m : ℕ} (y : Bits m) : List (ℕ × Bool) :=
  List.ofFn (fun j => (j.val,y j))

theorem patch_physical {m n : ℕ} (ports : Fin m ↪ Fin n) (x : Bits n) (y : Bits m) :
    patch (pattern y) (List.ofFn (fun j => (ports j).val)) (List.ofFn x) =
      List.ofFn (fillPorts ports x y) := by
  classical
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    have hkn : k < n := by simpa using hk'
    let i : Fin n := ⟨k,hkn⟩
    simp only [patch,List.getElem_map,List.getElem_zipIdx,List.getElem_ofFn,Nat.zero_add]
    change patchBit (pattern y) (List.ofFn (fun j => (ports j).val)) (x i,i.val) =
      fillPorts ports x y i
    by_cases hi : i ∈ Set.range ports
    · obtain ⟨j,hj⟩ := hi
      rw [← hj]
      rw [fillPorts_on_port]
      apply patchBit_match
      · refine ⟨(j.val,y j), ?_, ?_⟩
        · exact List.mem_ofFn.mpr ⟨j,rfl⟩
        · simp
      · intro a ha he
        obtain ⟨q,rfl⟩ := List.mem_ofFn.mp ha
        simp only [lookup_ofFn] at he
        have hq : q = j := ports.injective (Fin.ext he.symm)
        simp [hq]
    · rw [fillPorts_off_port ports x y i hi]
      apply patchBit_no_match
      intro a ha he
      obtain ⟨q,rfl⟩ := List.mem_ofFn.mp ha
      simp only [lookup_ofFn] at he
      exact hi ⟨q,Fin.ext he.symm⟩

end AmplitudeNorm.MonomialMachinePlacement
