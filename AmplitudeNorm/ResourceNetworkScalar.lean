import AmplitudeNorm.ResourcePrimitiveCompiler
import AmplitudeNorm.BooleanResourceBlocksEvaluation
import AmplitudeNorm.AlgebraicFieldMerge
import AmplitudeNorm.LibraryFieldRetraction
import PlanarHom.MaterializedFieldListMachines

/-! One fixed field contains every literal occurrence scalar. The variable
source circuit's total scalar is computed by an actual exact FP list-product
machine, with no scalar-evaluation oracle and no change of emitted gadgets. -/
noncomputable section
namespace AmplitudeNorm.ResourceNetworkScalar
open ResourcePrimitives ResourcePrimitiveCompiler BooleanResourceBlocks
open PlanarHom Complexity ArithmeticCircuitPrimitives PairProjectionMachines RelationalOracle

variable {G : Library} (C : (P : Primitive) → Dyadic G (shape P) (ResourcePrimitives.matrix P))

def sharedField : AlgebraicDataField := Classical.choose
  (AlgebraicFieldMerge.exists_common_field (fun P => (C P).field))

theorem field_le (P : Primitive) : (C P).field.fixedField ≤ (sharedField C).fixedField :=
  Classical.choose_spec (AlgebraicFieldMerge.exists_common_field (fun P => (C P).field)) P

def primitiveValue (P : Primitive) (d : ℕ) : (sharedField C).fixedField :=
  IntermediateField.inclusion (field_le C P) ((C P).scalar d)

@[simp] theorem primitiveValue_coe (P : Primitive) (d : ℕ) :
    (primitiveValue C P d : ℂ) = ((C P).scalar d : ℂ) := rfl

theorem primitiveValue_ne_zero (P : Primitive) (d : ℕ) : primitiveValue C P d ≠ 0 := by
  intro h
  apply (C P).scalar_ne_zero d
  exact (IntermediateField.inclusion_injective (field_le C P)) (h.trans (map_zero _).symm)

theorem fp_primitiveValue (P : Primitive) :
    FP BitEncoding.unaryNat (sharedField C).fieldEncoding (primitiveValue C P) :=
  (C P).scalar_fp.comp (AlgebraicFieldMerge.fp_inclusion (C P).field (sharedField C) (field_le C P))

def primitiveProduct (ps : List Primitive) (d : ℕ) : (sharedField C).fixedField :=
  (ps.map (fun P => primitiveValue C P d)).prod

theorem fp_primitiveProduct (ps : List Primitive) :
    FP BitEncoding.unaryNat (sharedField C).fieldEncoding (primitiveProduct C ps) := by
  induction ps with
  | nil => exact fp_const _ _ 1
  | cons P ps ih =>
    exact ((fp_primitiveValue C P).pair ih).comp (sharedField C).fp_field_multiplication

theorem primitiveProduct_ne_zero (ps : List Primitive) (d : ℕ) : primitiveProduct C ps d ≠ 0 := by
  apply List.prod_ne_zero
  intro ha
  obtain ⟨P,hP,he⟩ := List.mem_map.mp ha
  exact primitiveValue_ne_zero C P d he

def blockValue (g : Fin 5) (d : ℕ) : (sharedField C).fixedField :=
  primitiveProduct C (block g).primitives d

theorem fp_blockValue (g : Fin 5) : FP BitEncoding.unaryNat (sharedField C).fieldEncoding (blockValue C g) :=
  fp_primitiveProduct C _

theorem blockValue_ne_zero (g : Fin 5) (d : ℕ) : blockValue C g d ≠ 0 := primitiveProduct_ne_zero C _ d

theorem blockValue_coe (g : Fin 5) (d : ℕ) :
    (blockValue C g d : ℂ) = (block g).scalar (fun P => ((C P).scalar d : ℂ)) := by
  rw [Block.scalar_eq_prod]
  simp [blockValue,primitiveProduct,primitiveValue,List.map_map,Function.comp_def]

/-- Invalid source tags have scalar one, matching the physical compiler's
identity fallback. Every valid tag retains its actual block scalar. -/
def select : List (Fin 5) → ℕ → ℕ → (sharedField C).fixedField
  | [],_,_ => 1
  | g::gs,d,tag => if tag=g.val then blockValue C g d else select gs d tag

theorem fp_select (gs : List (Fin 5)) :
    FP (BitEncoding.unaryNat.prod BitEncoding.nat) (sharedField C).fieldEncoding (fun q => select C gs q.1 q.2) := by
  have hd := fp_fst BitEncoding.unaryNat BitEncoding.nat
  have ht := fp_snd BitEncoding.unaryNat BitEncoding.nat
  induction gs with
  | nil => exact fp_const _ _ 1
  | cons g gs ih =>
    have he := (ht.pair (fp_const _ _ g.val)).comp NatListSumMachines.fp_equal
    exact he.ite (hd.comp (fp_blockValue C g)) ih

theorem select_present (gs : List (Fin 5)) (g : Fin 5) (hg : g∈gs) (d : ℕ) :
    select C gs d g.val=blockValue C g d := by
  induction gs with
  | nil => simp at hg
  | cons j gs ih =>
    by_cases h : g=j
    · subst j; simp [select]
    · have hv : g.val≠j.val := fun he => h (Fin.ext he)
      simp only [select,ite_eq_right hv]
      exact ih ((List.mem_cons.mp hg).resolve_left h)

theorem select_ne_zero (gs : List (Fin 5)) (d tag : ℕ) : select C gs d tag ≠ 0 := by
  induction gs with
  | nil => exact one_ne_zero
  | cons g gs ih =>
    dsimp only [select]
    split_ifs
    · exact blockValue_ne_zero C g d
    · exact ih

def rawBlockValue (d : ℕ) (r : RawGate) : (sharedField C).fixedField :=
  select C (List.finRange 5) d r.1

theorem fp_rawBlockValue :
    FP (BitEncoding.unaryNat.prod rawGateCodec) (sharedField C).fieldEncoding
      (fun q => rawBlockValue C q.1 q.2) :=
  ((fp_fst BitEncoding.unaryNat rawGateCodec).pair
    ((fp_snd BitEncoding.unaryNat rawGateCodec).comp (fp_fst BitEncoding.nat BitEncoding.nat.list))).comp
      (fp_select C (List.finRange 5))

def rawTotal (d : ℕ) (r : RawInstance) : (sharedField C).fixedField :=
  (r.2.1.map (rawBlockValue C d)).prod

theorem fp_rawTotal : FP (BitEncoding.unaryNat.prod rawInstanceCodec) (sharedField C).fieldEncoding
    (fun q => rawTotal C q.1 q.2) := by
  have hd := fp_fst BitEncoding.unaryNat rawInstanceCodec
  have hr := fp_snd BitEncoding.unaryNat rawInstanceCodec
  have hrest := hr.comp (fp_snd BitEncoding.nat
    (rawGateCodec.list.prod (BitEncoding.bool.list.prod BitEncoding.bool.list)))
  have hgs := hrest.comp (fp_fst rawGateCodec.list (BitEncoding.bool.list.prod BitEncoding.bool.list))
  have hm := ListContextMachines.fp_mapWithContext BitEncoding.unaryNat rawGateCodec
    (sharedField C).fieldEncoding (fun q => rawBlockValue C q.1 q.2) (fp_rawBlockValue C)
  exact ((hd.pair hgs).comp hm).comp (MaterializedFieldListMachines.fp_product (sharedField C).fieldBasis)

def totalValue (d : ℕ) (I : Instance CountingReferenceGates.library) : (sharedField C).fixedField :=
  (I.circuit.map (fun g => blockValue C g.gate d)).prod

theorem rawTotal_instance (d : ℕ) (I : Instance CountingReferenceGates.library) :
    rawTotal C d (instanceRaw I) = totalValue C d I := by
  unfold rawTotal instanceRaw totalValue
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro g hg
  exact select_present C (List.finRange 5) g.gate (List.mem_finRange g.gate) d

theorem fp_totalValue : FP (BitEncoding.unaryNat.prod (circuitCodec CountingReferenceGates.library))
    (sharedField C).fieldEncoding (fun q => totalValue C q.1 q.2) := by
  have hv : FP (circuitCodec CountingReferenceGates.library) rawInstanceCodec
      (instanceRaw (G := CountingReferenceGates.library)) := fp_code_view _ _ _ (fun _ => rfl)
  exact (((fp_fst BitEncoding.unaryNat _).pair
    ((fp_snd BitEncoding.unaryNat _).comp hv)).comp (fp_rawTotal C)).congr
      (fun q => rawTotal_instance C q.1 q.2)

theorem totalValue_ne_zero (d : ℕ) (I : Instance CountingReferenceGates.library) : totalValue C d I ≠ 0 := by
  apply List.prod_ne_zero
  intro ha
  obtain ⟨g,hg,he⟩ := List.mem_map.mp ha
  exact blockValue_ne_zero C g.gate d he

theorem totalValue_coe (d : ℕ) (I : Instance CountingReferenceGates.library) :
    (totalValue C d I : ℂ) =
      (I.circuit.map (fun g => (block g.gate).scalar (fun P => ((C P).scalar d : ℂ)))).prod := by
  simp [totalValue,List.map_map,Function.comp_def,blockValue_coe]

end AmplitudeNorm.ResourceNetworkScalar
