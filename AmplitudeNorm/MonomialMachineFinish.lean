import AmplitudeNorm.MonomialMachineLists
import AmplitudeNorm.MonomialMachineBounds

noncomputable section
namespace AmplitudeNorm.MonomialMachineFinish
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open MonomialMachineLists

private theorem lookup_get (xs : List Bool) (i : ℕ) (hi : i < xs.length) :
    lookup xs i false = xs[i] := by
  have h := lookup_ofFn (fun j : Fin xs.length => xs[j.val]) ⟨i, hi⟩ false
  simpa using h

private def mismatch (p : List Bool × (Bool × ℕ)) : Bool :=
  decide (p.2.1 ≠ lookup p.1 p.2.2 false)

private theorem fp_mismatch :
    FP (BitEncoding.bool.list.prod (BitEncoding.bool.prod BitEncoding.nat))
      BitEncoding.bool mismatch := by
  have hc := fp_fst BitEncoding.bool.list (BitEncoding.bool.prod BitEncoding.nat)
  have hi := fp_snd BitEncoding.bool.list (BitEncoding.bool.prod BitEncoding.nat)
  have hb := hi.comp (fp_fst BitEncoding.bool BitEncoding.nat)
  have hk := hi.comp (fp_snd BitEncoding.bool BitEncoding.nat)
  exact (hb.pair ((hc.pair hk).comp (fp_lookup BitEncoding.bool false))).comp
    (fp_bool_gate (fun p => decide (p.1 ≠ p.2)))

private def equalLists (p : List Bool × List Bool) : Bool :=
  decide (p.1.length = p.2.length) &&
    !(p.1.zipIdx.any (fun a => mismatch (p.2, a)))

private theorem equalLists_eq (p : List Bool × List Bool) :
    equalLists p = decide (p.1 = p.2) := by
  rcases p with ⟨xs, ys⟩
  apply Bool.eq_iff_iff.mpr
  simp only [equalLists, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.any_eq_false, mismatch, not_not]
  constructor
  · rintro ⟨hl, h⟩
    apply List.ext_getElem hl
    intro i hi hj
    have hh := h (xs[i], i) (List.mem_iff_getElem.mpr ⟨i, by simpa, by simp⟩)
    simpa only [lookup_get ys i hj] using hh
  · intro he
    subst ys
    refine ⟨rfl, ?_⟩
    intro a ha
    obtain ⟨i, hi, hai⟩ := List.mem_iff_getElem.mp ha
    have hi' : i < xs.length := by simpa using hi
    have he : a = (xs[i], i) := by simpa using hai.symm
    rw [he]
    exact (lookup_get xs i hi').symm

/-- Equality of arbitrary Boolean lists is a genuine bit machine. -/
theorem fp_bool_list_equal :
    FP (BitEncoding.bool.list.prod BitEncoding.bool.list) BitEncoding.bool
      (fun p => decide (p.1 = p.2)) := by
  have hx := fp_fst BitEncoding.bool.list BitEncoding.bool.list
  have hy := fp_snd BitEncoding.bool.list BitEncoding.bool.list
  have hl := ((hx.comp (ListCodecMachines.fp_length BitEncoding.bool)).pair
    (hy.comp (ListCodecMachines.fp_length BitEncoding.bool))).comp NatListSumMachines.fp_equal
  have hm := (hy.pair (hx.comp (ListIndexMachines.fp_zipIdx BitEncoding.bool))).comp
    (ListContextMachines.fp_mapWithContext BitEncoding.bool.list
      (BitEncoding.bool.prod BitEncoding.nat) BitEncoding.bool mismatch fp_mismatch)
  have ha := (hm.comp (ListPredicateMachines.fp_any BitEncoding.bool id (fp_id BitEncoding.bool))).comp
    (fp_bool_unary BitEncoding.bool not)
  exact ((hl.pair ha).comp (fp_bool_gate (fun p => p.1 && p.2))).congr
    (fun p => by simpa [Function.comp_def, List.any_map, equalLists] using equalLists_eq p)

/-- Compare the computed output string and emit its product, or zero. -/
theorem fp_finish (G : Library) :
    FP ((BitEncoding.bool.list.prod G.entryEncoding.list).prod BitEncoding.bool.list)
      G.fieldEncoding (fun p => if p.1.1 = p.2 then (p.1.2.map G.fieldEntry).prod else 0) := by
  have hs := fp_fst (BitEncoding.bool.list.prod G.entryEncoding.list) BitEncoding.bool.list
  have ht := fp_snd (BitEncoding.bool.list.prod G.entryEncoding.list) BitEncoding.bool.list
  have hb := hs.comp (fp_fst BitEncoding.bool.list G.entryEncoding.list)
  have hw := hs.comp (fp_snd BitEncoding.bool.list G.entryEncoding.list)
  exact ((hb.pair ht).comp fp_bool_list_equal).ite
    (hw.comp G.fp_entry_word_canonical) (fp_const _ G.fieldEncoding 0)

end AmplitudeNorm.MonomialMachineFinish
