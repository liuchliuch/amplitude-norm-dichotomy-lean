import AmplitudeNorm.MonomialMachinePlacement
import AmplitudeNorm.MonomialMachineBounds
import AmplitudeNorm.CircuitCodec

/-! The finite transition table is fixed with the library. At runtime only
one current bit vector and one entry word are stored. -/
noncomputable section
namespace AmplitudeNorm.MonomialMachineTransition
open PlanarHom PlanarHom.Complexity
open PairProjectionMachines ArithmeticCircuitPrimitives MonomialMachineLists
open MonomialMachinePlacement RelationalOracle

variable (G : Library)
abbrev Row := (g : Fin G.gateCount) × Bits (G.arity g)
abbrev State := List Bool × List G.EntryIndex

def stateEncoding : BitEncoding (State G) := BitEncoding.bool.list.prod G.entryEncoding.list

def nextLocal (hG : ∀ g, IsMonomial (G.matrix g)) (r : Row G) : Bits (G.arity r.1) :=
  Classical.choose ((hG r.1).1 r.2)

theorem nextLocal_nonzero (hG : ∀ g, IsMonomial (G.matrix g)) (r : Row G) :
    G.matrix r.1 (nextLocal G hG r) r.2 ≠ 0 :=
  (Classical.choose_spec ((hG r.1).1 r.2)).1

def entry (hG : ∀ g, IsMonomial (G.matrix g)) (r : Row G) : G.EntryIndex :=
  ⟨r.1,nextLocal G hG r,r.2⟩

def rowTest (r : Row G) (xs : List Bool) (p : RawGate) : Bool :=
  decide (p.1 = r.1.val) &&
    decide (∀ j : Fin (G.arity r.1), lookup xs (lookup p.2 j.val 0) false = r.2 j)

def branch (hG : ∀ g, IsMonomial (G.matrix g)) (r : Row G)
    (s : State G) (p : RawGate) : State G :=
  (patch (pattern (nextLocal G hG r)) p.2 s.1, s.2 ++ [entry G hG r])

def selectRows (hG : ∀ g, IsMonomial (G.matrix g)) :
    List (Row G) → State G → RawGate → State G
  | [], s, _ => s
  | r :: rows, s, p => if rowTest G r s.1 p then branch G hG r s p else selectRows hG rows s p

def table : List (Row G) := Finset.univ.toList

def step (hG : ∀ g, IsMonomial (G.matrix g)) (s : State G) (p : RawGate) : State G :=
  selectRows G hG (table G) s p

theorem fp_rowTest (r : Row G) :
    FP ((stateEncoding G).prod rawGateCodec) BitEncoding.bool
      (fun p => rowTest G r p.1.1 p.2) := by
  let e := (stateEncoding G).prod rawGateCodec
  have hs := fp_fst (stateEncoding G) rawGateCodec
  have hp := fp_snd (stateEncoding G) rawGateCodec
  have hx := hs.comp (fp_fst BitEncoding.bool.list G.entryEncoding.list)
  have hg := hp.comp (fp_fst BitEncoding.nat BitEncoding.nat.list)
  have hw := hp.comp (fp_snd BitEncoding.nat BitEncoding.nat.list)
  have he := (hg.pair (fp_const e BitEncoding.nat r.1.val)).comp NatListSumMachines.fp_equal
  have hj (j : Fin (G.arity r.1)) :=
    (hw.pair (fp_const e BitEncoding.nat j.val)).comp (fp_lookup BitEncoding.nat 0)
  have hb (j : Fin (G.arity r.1)) := (hx.pair (hj j)).comp (fp_lookup BitEncoding.bool false)
  have ht (j : Fin (G.arity r.1)) := (hb j).comp
    (fp_bool_unary BitEncoding.bool (fun b => decide (b = r.2 j)))
  have hall := FiniteRationalCircuits.fp_all e Finset.univ
    (fun p j => decide (lookup p.1.1 (lookup p.2.2 j.val 0) false = r.2 j)) ht
  exact ((he.pair hall).comp (fp_bool_gate (fun p => p.1 && p.2))).congr (fun p => by
    simp only [Function.comp_apply,rowTest,Finset.mem_univ,true_implies,decide_eq_true_eq])

theorem fp_branch (hG : ∀ g, IsMonomial (G.matrix g)) (r : Row G) :
    FP ((stateEncoding G).prod rawGateCodec) (stateEncoding G)
      (fun p => branch G hG r p.1 p.2) := by
  let e := (stateEncoding G).prod rawGateCodec
  have hs := fp_fst (stateEncoding G) rawGateCodec
  have hp := fp_snd (stateEncoding G) rawGateCodec
  have hx := hs.comp (fp_fst BitEncoding.bool.list G.entryEncoding.list)
  have hz := hs.comp (fp_snd BitEncoding.bool.list G.entryEncoding.list)
  have hw := hp.comp (fp_snd BitEncoding.nat BitEncoding.nat.list)
  have hb := (hw.pair hx).comp (fp_patch (pattern (nextLocal G hG r)))
  have hz' := (hz.pair (fp_const e G.entryEncoding.list [entry G hG r])).comp
    (ListMutationMachines.fp_append G.entryEncoding)
  exact hb.pair hz'

theorem fp_selectRows (hG : ∀ g, IsMonomial (G.matrix g)) (rows : List (Row G)) :
    FP ((stateEncoding G).prod rawGateCodec) (stateEncoding G)
      (fun p => selectRows G hG rows p.1 p.2) := by
  induction rows with
  | nil => exact fp_fst (stateEncoding G) rawGateCodec
  | cons r rows ih =>
    have ht : FP ((stateEncoding G).prod rawGateCodec) BitEncoding.bool
        (fun p => decide (rowTest G r p.1.1 p.2 = true)) :=
      (fp_rowTest G r).congr (fun _ => by simp)
    exact ht.ite (fp_branch G hG r) ih

theorem fp_step (hG : ∀ g, IsMonomial (G.matrix g)) :
    FP ((stateEncoding G).prod rawGateCodec) (stateEncoding G)
      (fun p => step G hG p.1 p.2) := fp_selectRows G hG (table G)

theorem selectRows_lengths (hG : ∀ g, IsMonomial (G.matrix g))
    (rows : List (Row G)) (s : State G) (p : RawGate) :
    (selectRows G hG rows s p).1.length = s.1.length ∧
    (selectRows G hG rows s p).2.length ≤ s.2.length + 1 := by
  induction rows with
  | nil => simp [selectRows]
  | cons r rows ih =>
    simp only [selectRows]
    split_ifs
    · simp [branch]
    · exact ih

theorem step_lengths (hG : ∀ g, IsMonomial (G.matrix g)) (s : State G) (p : RawGate) :
    (step G hG s p).1.length = s.1.length ∧
    (step G hG s p).2.length ≤ s.2.length + 1 := selectRows_lengths G hG (table G) s p

theorem rowTest_physical {n : ℕ} (r : Row G) (x : Bits n) (p : PlacedGate G n) :
    rowTest G r (List.ofFn x) (gateRaw p) = decide (r = ⟨p.gate,x ∘ p.wires⟩) := by
  classical
  rcases r with ⟨g,v⟩
  rcases p with ⟨g',w⟩
  by_cases hg : g = g'
  · subst g'
    simp only [rowTest,gateRaw,lookup_ofFn,decide_true,Bool.true_and]
    congr 1
    simp [funext_iff,Function.comp_def,eq_comm]
  · have hv : g'.val ≠ g.val := fun h => hg (Fin.ext h.symm)
    have hr : (⟨g,v⟩ : Row G) ≠ ⟨g',x ∘ w⟩ := fun h => hg (congrArg Sigma.fst h)
    simp [rowTest,gateRaw,hv,hr]

def physicalRow {n : ℕ} (p : PlacedGate G n) (x : Bits n) : Row G :=
  ⟨p.gate,x ∘ p.wires⟩

def physicalNext (hG : ∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (p : PlacedGate G n) (x : Bits n) : Bits n :=
  fillPorts p.wires x (nextLocal G hG (physicalRow G p x))

theorem selectRows_physical (hG : ∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (p : PlacedGate G n) (x : Bits n) (w : List G.EntryIndex) (rows : List (Row G))
    (hmem : physicalRow G p x ∈ rows) :
    selectRows G hG rows (List.ofFn x,w) (gateRaw p) =
      (List.ofFn (physicalNext G hG p x),w ++ [entry G hG (physicalRow G p x)]) := by
  induction rows with
  | nil => simp at hmem
  | cons r rows ih =>
    simp only [selectRows,rowTest_physical]
    by_cases hr : r = physicalRow G p x
    · subst r
      simp only [physicalRow,decide_true,ite_true,branch]
      congr 1
      exact patch_physical p.wires x _
    · have hm : physicalRow G p x ∈ rows := by
        rcases List.mem_cons.mp hmem with h | h
        · exact (hr h.symm).elim
        · exact h
      have hr' : r ≠ ⟨p.gate,x ∘ p.wires⟩ := hr
      simp only [hr',decide_false]
      exact ih hm


theorem step_physical (hG : ∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (p : PlacedGate G n) (x : Bits n) (w : List G.EntryIndex) :
    step G hG (List.ofFn x,w) (gateRaw p) =
      (List.ofFn (physicalNext G hG p x),w ++ [entry G hG (physicalRow G p x)]) :=
  selectRows_physical G hG p x w (table G) (by simp [table])

end AmplitudeNorm.MonomialMachineTransition
