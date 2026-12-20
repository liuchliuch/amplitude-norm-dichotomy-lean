import AmplitudeNorm.CliffordAnchorSemantics
import AmplitudeNorm.CliffordFiniteEncoding

/-! The fixed finite gate/phase-pattern table compiles to an actual bit machine.
The state retains the full signed tableau, one nonzero anchor, and its exact
finite-alphabet multiplier word. -/
noncomputable section
namespace AmplitudeNorm.CliffordAnchorTransition
open CliffordTableau CliffordAnchorSemantics StabilizerRatioMachine
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives RelationalOracle
open MonomialMachineLists MonomialMachinePlacement

variable (G : Library) (D : DiagonalUnaryFrame)
variable (hD : ∀ g, IsClifford (D.conjugate (G.matrix g)))

abbrev RawState := List RawLabel × (List Bool × List (Pattern G))
def patternEncoding : BitEncoding (Pattern G) := CliffordFiniteEncoding.encoding (Pattern G)
def stateEncoding : BitEncoding (RawState G) :=
  rawLabelEncoding.list.prod (BitEncoding.bool.list.prod (patternEncoding G).list)

-- Each local output pattern is fixed program data, while wires and full state
-- bit vectors remain dynamically sized machine input.
def localCode {m : ℕ} (a : Bits m) (s : RawState G) (p : RawGate) : ℕ :=
  rawRatio (s.1,(patch (pattern a) p.2 s.2.1,s.2.1))

def rowTest (r : Pattern G) (s : RawState G) (p : RawGate) : Bool :=
  decide (p.1 = r.1.val) && decide (∀ a : Bits (G.arity r.1), localCode G a s p = (r.2 a).val)

def updateRows (rs : List RawLabel) (p : RawGate) : List RawLabel :=
  rs.map (fun l => CliffordTableau.step G D hD l p)

def branch (r : Pattern G) (s : RawState G) (p : RawGate) : RawState G :=
  (updateRows G D hD s.1 p,patch (pattern (nextBits G D r)) p.2 s.2.1,s.2.2 ++ [r])

def selectRows : List (Pattern G) → RawState G → RawGate → RawState G
  | [],s,_ => s
  | r::rs,s,p => if rowTest G r s p then branch G D hD r s p else selectRows rs s p

def rawStep (s : RawState G) (p : RawGate) : RawState G :=
  selectRows G D hD Finset.univ.toList s p

theorem fp_localCode {m : ℕ} (a : Bits m) :
    FP ((stateEncoding G).prod rawGateCodec) BitEncoding.nat (fun p => localCode G a p.1 p.2) := by
  have hs := fp_fst (stateEncoding G) rawGateCodec
  have hp := fp_snd (stateEncoding G) rawGateCodec
  have hr := hs.comp (fp_fst rawLabelEncoding.list (BitEncoding.bool.list.prod (patternEncoding G).list))
  have hz := (hs.comp (fp_snd rawLabelEncoding.list (BitEncoding.bool.list.prod (patternEncoding G).list))).comp
    (fp_fst BitEncoding.bool.list (patternEncoding G).list)
  have hw := hp.comp (fp_snd BitEncoding.nat BitEncoding.nat.list)
  have hy := (hw.pair hz).comp (fp_patch (pattern a))
  exact (hr.pair (hy.pair hz)).comp fp_rawRatio

theorem fp_rowTest (r : Pattern G) :
    FP ((stateEncoding G).prod rawGateCodec) BitEncoding.bool (fun p => rowTest G r p.1 p.2) := by
  let e := (stateEncoding G).prod rawGateCodec
  have hg := (fp_snd (stateEncoding G) rawGateCodec).comp (fp_fst BitEncoding.nat BitEncoding.nat.list)
  have ht := (hg.pair (fp_const e BitEncoding.nat r.1.val)).comp NatListSumMachines.fp_equal
  have hc (a : Bits (G.arity r.1)) :=
    ((fp_localCode G a).pair (fp_const e BitEncoding.nat (r.2 a).val)).comp NatListSumMachines.fp_equal
  have hall := FiniteRationalCircuits.fp_all e Finset.univ
    (fun p a => decide (localCode G a p.1 p.2 = (r.2 a).val)) hc
  exact ((ht.pair hall).comp (fp_bool_gate (fun p => p.1 && p.2))).congr (fun p => by
    simp only [rowTest,Function.comp_apply,Finset.mem_univ,true_implies,decide_eq_true_eq])

theorem fp_updateRows : FP (rawLabelEncoding.list.prod rawGateCodec) rawLabelEncoding.list
    (fun p => updateRows G D hD p.1 p.2) := by
  have hb := ((fp_snd rawGateCodec rawLabelEncoding).pair (fp_fst rawGateCodec rawLabelEncoding)).comp
    (CliffordTableau.fp_step G D hD)
  have hm := ListContextMachines.fp_mapWithContext rawGateCodec rawLabelEncoding rawLabelEncoding
    (fun p => CliffordTableau.step G D hD p.2 p.1) hb
  exact ((fp_snd rawLabelEncoding.list rawGateCodec).pair
    (fp_fst rawLabelEncoding.list rawGateCodec)).comp hm

theorem fp_branch (r : Pattern G) : FP ((stateEncoding G).prod rawGateCodec) (stateEncoding G)
    (fun p => branch G D hD r p.1 p.2) := by
  have hs := fp_fst (stateEncoding G) rawGateCodec
  have hp := fp_snd (stateEncoding G) rawGateCodec
  have hr := hs.comp (fp_fst rawLabelEncoding.list (BitEncoding.bool.list.prod (patternEncoding G).list))
  have hz := (hs.comp (fp_snd rawLabelEncoding.list (BitEncoding.bool.list.prod (patternEncoding G).list))).comp
    (fp_fst BitEncoding.bool.list (patternEncoding G).list)
  have hv := (hs.comp (fp_snd rawLabelEncoding.list (BitEncoding.bool.list.prod (patternEncoding G).list))).comp
    (fp_snd BitEncoding.bool.list (patternEncoding G).list)
  have hw := hp.comp (fp_snd BitEncoding.nat BitEncoding.nat.list)
  have hr' := (hr.pair hp).comp (fp_updateRows G D hD)
  have hz' := (hw.pair hz).comp (fp_patch (pattern (nextBits G D r)))
  have hv' := (hv.pair (fp_const _ (patternEncoding G).list [r])).comp
    (ListMutationMachines.fp_append (patternEncoding G))
  exact hr'.pair (hz'.pair hv')

theorem fp_selectRows (rs : List (Pattern G)) :
    FP ((stateEncoding G).prod rawGateCodec) (stateEncoding G) (fun p => selectRows G D hD rs p.1 p.2) := by
  induction rs with
  | nil => exact fp_fst (stateEncoding G) rawGateCodec
  | cons r rs ih =>
    have ht : FP ((stateEncoding G).prod rawGateCodec) BitEncoding.bool
        (fun p => decide (rowTest G r p.1 p.2 = true)) :=
      (fp_rowTest G r).congr (fun _ => by simp only [Bool.decide_coe])
    exact ht.ite (fp_branch G D hD r) ih

theorem fp_rawStep : FP ((stateEncoding G).prod rawGateCodec) (stateEncoding G)
    (fun p => rawStep G D hD p.1 p.2) := fp_selectRows G D hD _

def encodeState {n : ℕ} (s : State G n) : RawState G :=
  (s.1.map encodeLabel,List.ofFn s.2.1,s.2.2)

theorem localCode_physical {n : ℕ} (s : State G n) (p : PlacedGate G n) (a : Bits (G.arity p.gate)) :
    localCode G a (encodeState G s) (gateRaw p) = (phaseMap G s p a).val := by
  simp only [localCode,encodeState,gateRaw,patch_physical]
  rfl

theorem rowTest_physical {n : ℕ} (s : State G n) (p : PlacedGate G n) (r : Pattern G) :
    rowTest G r (encodeState G s) (gateRaw p) = decide (r = physicalPattern G s p) := by
  classical
  rcases r with ⟨g,f⟩
  rcases p with ⟨g',w⟩
  by_cases hg : g = g'
  · subst g'
    simp only [rowTest,gateRaw,decide_true,Bool.true_and]
    have hlocal (a : Bits (G.arity g)) : localCode G a (encodeState G s) (g.val,List.ofFn (fun j => (w j).val)) =
        (phaseMap G s ⟨g,w⟩ a).val := localCode_physical G s ⟨g,w⟩ a
    simp only [hlocal]
    congr 1
    simp [physicalPattern,funext_iff,← Fin.ext_iff,eq_comm]
  · have hv : g'.val ≠ g.val := fun h => hg (Fin.ext h.symm)
    have hr : (⟨g,f⟩ : Pattern G) ≠ physicalPattern G s ⟨g',w⟩ :=
      fun h => hg (congrArg Sigma.fst h)
    simp [rowTest,gateRaw,hv,hr]

theorem updateRows_physical {n : ℕ} (s : State G n) (p : PlacedGate G n) :
    updateRows G D hD (s.1.map encodeLabel) (gateRaw p) =
      (s.1.map (physicalStep G D hD p)).map encodeLabel := by
  simp [updateRows,List.map_map,Function.comp_def,CliffordTableau.step_physical]

theorem branch_physical {n : ℕ} (s : State G n) (p : PlacedGate G n) :
    branch G D hD (physicalPattern G s p) (encodeState G s) (gateRaw p) =
      encodeState G (CliffordAnchorSemantics.step G D hD s p) := by
  simp only [branch,encodeState,CliffordAnchorSemantics.step,gateRaw]
  rw [show updateRows G D hD (s.1.map encodeLabel) (p.gate.val,List.ofFn (fun j => (p.wires j).val)) =
    (s.1.map (physicalStep G D hD p)).map encodeLabel from updateRows_physical G D hD s p]
  rw [patch_physical]

theorem selectRows_physical {n : ℕ} (s : State G n) (p : PlacedGate G n)
    (rs : List (Pattern G)) (hr : physicalPattern G s p ∈ rs) :
    selectRows G D hD rs (encodeState G s) (gateRaw p) =
      encodeState G (CliffordAnchorSemantics.step G D hD s p) := by
  induction rs with
  | nil => simp at hr
  | cons r rs ih =>
    rw [selectRows,rowTest_physical]
    by_cases he : r = physicalPattern G s p
    · subst r
      simp only [decide_true,ite_true]
      exact branch_physical G D hD s p
    · rw [ite_eq_right (by simpa using he)]
      exact ih ((List.mem_cons.mp hr).resolve_left (Ne.symm he))

theorem rawStep_physical {n : ℕ} (s : State G n) (p : PlacedGate G n) :
    rawStep G D hD (encodeState G s) (gateRaw p) =
      encodeState G (CliffordAnchorSemantics.step G D hD s p) :=
  selectRows_physical G D hD s p _ (by simp)

end AmplitudeNorm.CliffordAnchorTransition
