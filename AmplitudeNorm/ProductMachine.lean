import AmplitudeNorm.ProductMachineFold
import AmplitudeNorm.ProductMachinePlacement
import PlanarHom.MaterializedFieldListMachines

/-! Genuine fixed-field exact simulation of product-preserving libraries. -/
noncomputable section
namespace AmplitudeNorm.ProductMachine
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open RelationalOracle ProductMachineTransition ProductMachineWordTrace MonomialMachineLists
variable (G : Library) (D : ProductMachineFieldSemantics.LocalData G)

def initialState (x : List Bool) : State G := (1, x.map (fun b => initial G (some b)))
theorem initialState_base (x : List Bool) : ProductMachineFold.Base G D (initialState G x) := by
  constructor
  · exact ⟨[],by simp,rfl⟩
  · intro v hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    exact ⟨[],some b,by simp,rfl⟩

def prepare (r : RawInstance) : ProductMachineFold.Input G D :=
  ⟨(initialState G r.2.2.1,r.2.1), initialState_base G D _⟩

theorem fp_prepare : FP rawInstanceCodec (ProductMachineFold.inputEncoding G D) (prepare G D) := by
  have hr := fp_snd BitEncoding.nat (rawGateCodec.list.prod (BitEncoding.bool.list.prod BitEncoding.bool.list))
  have hg := hr.comp (fp_fst rawGateCodec.list (BitEncoding.bool.list.prod BitEncoding.bool.list))
  have he := hr.comp (fp_snd rawGateCodec.list (BitEncoding.bool.list.prod BitEncoding.bool.list))
  have hx := he.comp (fp_fst BitEncoding.bool.list BitEncoding.bool.list)
  have hm := ListMapMachines.fp_map BitEncoding.bool (vecEncoding G)
    (fun b => initial G (some b)) (fp_bool_unary _ _)
  have hs := (fp_const rawInstanceCodec G.fieldEncoding 1).pair (hx.comp hm)
  exact (hs.pair hg).transportOutput (fun _ => rfl)

def select (q : List (Vec G) × (Bool × ℕ)) : G.fixedField :=
  if q.2.1 then (lookup q.1 q.2.2 (0,0)).2 else (lookup q.1 q.2.2 (0,0)).1

theorem fp_select : FP ((vecEncoding G).list.prod (BitEncoding.bool.prod BitEncoding.nat))
    G.fieldEncoding (select G) := by
  have hx := fp_fst (vecEncoding G).list (BitEncoding.bool.prod BitEncoding.nat)
  have hy := fp_snd (vecEncoding G).list (BitEncoding.bool.prod BitEncoding.nat)
  have hb := hy.comp (fp_fst BitEncoding.bool BitEncoding.nat)
  have hi := hy.comp (fp_snd BitEncoding.bool BitEncoding.nat)
  have hv := (hx.pair hi).comp (fp_lookup (vecEncoding G) (0,0))
  have ht : FP ((vecEncoding G).list.prod (BitEncoding.bool.prod BitEncoding.nat)) BitEncoding.bool
      (fun q => decide (q.2.1 = true)) := hb.congr (fun q => by simp)
  exact ht.ite (hv.comp (fp_snd G.fieldEncoding G.fieldEncoding))
    (hv.comp (fp_fst G.fieldEncoding G.fieldEncoding))

def finish (q : State G × List Bool) : G.fixedField :=
  q.1.1 * (q.2.zipIdx.map (fun b => select G (q.1.2,b))).prod

theorem fp_finish : FP ((stateEncoding G).prod BitEncoding.bool.list) G.fieldEncoding (finish G) := by
  have hs := fp_fst (stateEncoding G) BitEncoding.bool.list
  have hy := fp_snd (stateEncoding G) BitEncoding.bool.list
  have hd := hs.comp (fp_fst G.fieldEncoding (vecEncoding G).list)
  have hx := hs.comp (fp_snd G.fieldEncoding (vecEncoding G).list)
  have hz := hy.comp (ListIndexMachines.fp_zipIdx BitEncoding.bool)
  have hm := (hx.pair hz).comp (ListContextMachines.fp_mapWithContext (vecEncoding G).list
    (BitEncoding.bool.prod BitEncoding.nat) G.fieldEncoding (select G) (fp_select G))
  exact (hd.pair (hm.comp (MaterializedFieldListMachines.fp_product G.fieldBasis))).comp G.fp_field_multiplication

def evaluateRaw (r : RawInstance) : G.fixedField :=
  finish G (ProductMachineRaw.run G D r.2.1 (initialState G r.2.2.1),r.2.2.2)

theorem fp_evaluateRaw : FP rawInstanceCodec G.fieldEncoding (evaluateRaw G D) := by
  have hrun := (fp_prepare G D).comp (ProductMachineFold.fp_run G D)
  have hr := fp_snd BitEncoding.nat (rawGateCodec.list.prod (BitEncoding.bool.list.prod BitEncoding.bool.list))
  have he := hr.comp (fp_snd rawGateCodec.list (BitEncoding.bool.list.prod BitEncoding.bool.list))
  have hy := he.comp (fp_snd BitEncoding.bool.list BitEncoding.bool.list)
  exact (hrun.pair hy).comp (fp_finish G)

theorem selectGates_present (gs : List (Fin G.gateCount)) (g : Fin G.gateCount)
    (hg : g ∈ gs) (s : State G) (w : List ℕ) :
    ProductMachineRaw.selectGates G D gs s (g.val,w) =
      gateStep G (D.perm g) (D.scalar g) (D.unary g) (s,w) := by
  induction gs with
  | nil => simp at hg
  | cons a gs ih =>
    by_cases ha : g = a
    · subst a; simp [ProductMachineRaw.selectGates]
    · have hv : g.val ≠ a.val := fun h => ha (Fin.ext h)
      simp only [List.mem_cons] at hg
      rw [ProductMachineRaw.selectGates, ite_eq_right hv]
      exact ih (hg.resolve_left ha)

theorem step_physical {n : ℕ} (s : ProductMachineFieldSemantics.State G n)
    (g : PlacedGate G n) :
    ProductMachineRaw.step G D (ProductMachinePlacement.encodeState s) (gateRaw g) =
      ProductMachinePlacement.encodeState (ProductMachineFieldSemantics.step D s g) := by
  rw [ProductMachineRaw.step, gateRaw, selectGates_present G D _ g.gate (List.mem_finRange _)]
  exact ProductMachinePlacement.gateStep_physical D s g

theorem run_physical {n : ℕ} (C : Circuit G n) (s : ProductMachineFieldSemantics.State G n) :
    ProductMachineRaw.run G D (C.map gateRaw) (ProductMachinePlacement.encodeState s) =
      ProductMachinePlacement.encodeState (ProductMachineFieldSemantics.run D C s) := by
  induction C generalizing s with
  | nil => rfl
  | cons g gs ih =>
    change ProductMachineRaw.run G D (gs.map gateRaw)
      (ProductMachineRaw.step G D (ProductMachinePlacement.encodeState s) (gateRaw g)) = _
    rw [step_physical, ih]
    rfl

theorem initialState_ofFn {n : ℕ} (x : Bits n) :
    initialState G (List.ofFn x) =
      ProductMachinePlacement.encodeState (ProductMachineFieldSemantics.basisState (G := G) x) := by
  apply Prod.ext
  · rfl
  · simp only [initialState, List.map_ofFn,
      ProductMachinePlacement.encodeVectors]
    apply congrArg List.ofFn
    funext i
    cases h : x i <;> simp [initial, ProductMachineFieldSemantics.basisState, h]

theorem finish_ofFn {n : ℕ} (s : ProductMachineFieldSemantics.State G n) (y : Bits n) :
    finish G (ProductMachinePlacement.encodeState s, List.ofFn y) =
      ProductMachineFieldSemantics.value s y := by
  have hz : (List.ofFn y).zipIdx = List.ofFn (fun i : Fin n => (y i,i.val)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  simp only [finish, hz, List.map_ofFn, List.prod_ofFn,
    ProductMachinePlacement.encodeVectors,
    ProductMachineFieldSemantics.value]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp only [Function.comp_apply, select, lookup_ofFn]
  cases y i <;> rfl

/-- Correctness on the target's unchanged physical circuit encoding. -/
theorem evaluateRaw_instance (i : Instance G) :
    evaluateRaw G D (instanceRaw i) = TargetStatement.exactValue i := by
  unfold evaluateRaw instanceRaw
  rw [initialState_ofFn, run_physical, finish_ofFn]
  exact ProductMachineFieldSemantics.evaluate_eq_exactValue D i

/-- Second easy branch: actual TM2 polynomial-time exact amplitude evaluation
for every literal product-preserving library, in the original fixed-field code. -/
theorem exactAmplitudeFP (h : ∀ g, IsProductPreserving (G.matrix g)) :
    TargetStatement.ExactAmplitudeFP G := by
  let D := ProductMachineFieldSemantics.localData G h
  have hv : FP (circuitCodec G) rawInstanceCodec (instanceRaw (G := G)) :=
    fp_code_view _ _ _ (fun _ => rfl)
  exact (hv.comp (fp_evaluateRaw G D)).congr (evaluateRaw_instance G D)

end AmplitudeNorm.ProductMachine
