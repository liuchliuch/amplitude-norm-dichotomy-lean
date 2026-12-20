import AmplitudeNorm.CliffordAnchorTransition
import AmplitudeNorm.LibraryFieldRetraction
import PlanarHom.MaterializedFieldListMachines

/-! Fixed auxiliary field and actual exact output machines for the anchor
simulator. No exponentially growing arithmetic accumulator is used in the
circuit fold: only a finite-alphabet word is materialized and multiplied here. -/
noncomputable section
namespace AmplitudeNorm.CliffordAnchorField
open CliffordAnchorSemantics CliffordAnchorTransition StabilizerRatioMachine
open PlanarHom Complexity ArithmeticCircuitPrimitives PairProjectionMachines

variable (G : Library) (D : DiagonalUnaryFrame) (hDa : ∀ b, IsAlgebraic ℚ (D.entry b))
variable (hD : ∀ g, IsClifford (D.conjugate (G.matrix g)))

abbrev ConstantIndex := Pattern G ⊕ (Bool ⊕ Fin 5)

def constant : ConstantIndex G → ℂ
  | .inl p => multiplier G D p
  | .inr (.inl b) => D.entry b
  | .inr (.inr k) => phaseValue k.val

theorem phase_algebraic (k : ℕ) : IsAlgebraic ℚ (phaseValue k) := by
  unfold phaseValue
  split_ifs
  · exact isAlgebraic_zero
  · exact (Complex.isIntegral_I ℚ).isAlgebraic.pow _

include hDa hD in
theorem constant_algebraic (a : ConstantIndex G) : IsAlgebraic ℚ (constant G D a) := by
  rcases a with p | (b | k)
  · apply CliffordAlgebraic.algebraic_sum
    intro a ha
    exact (CliffordFrameAlgebraic.framed_gate_algebraic G D hD p.1 _ a).mul (phase_algebraic _)
  · exact hDa b
  · exact phase_algebraic k.val

def field : AlgebraicDataField := AlgebraicDataField.forLibrary G (constant G D)
  (constant_algebraic G D hDa hD)

theorem library_le : G.fixedField ≤ (field G D hDa hD).fixedField :=
  AlgebraicDataField.libraryField_le G _ _

def value (a : ConstantIndex G) : (field G D hDa hD).fixedField :=
  ⟨constant G D a,AlgebraicDataField.extra_mem G _ _ a⟩

abbrev F := (field G D hDa hD).fixedField
abbrev encoding := (field G D hDa hD).fieldEncoding

def multiplierValue (r : Pattern G) : F G D hDa hD := value G D hDa hD (.inl r)
def frameValue (b : Bool) : F G D hDa hD := value G D hDa hD (.inr (.inl b))
def phaseConstant (k : Fin 5) : F G D hDa hD := value G D hDa hD (.inr (.inr k))

def wordValue (rs : List (Pattern G)) : F G D hDa hD := (rs.map (multiplierValue G D hDa hD)).prod
def frameWord (bs : List Bool) : F G D hDa hD := (bs.map (frameValue G D hDa hD)).prod

theorem fp_multiplierValue : FP (patternEncoding G) (encoding G D hDa hD)
    (multiplierValue G D hDa hD) :=
  CliffordFiniteEncoding.fp_lookup _ _ _ 0

theorem fp_frameValue : FP BitEncoding.bool (encoding G D hDa hD) (frameValue G D hDa hD) := by
  have hb : FP BitEncoding.bool BitEncoding.bool (fun b => decide (b=true)) :=
    (fp_id BitEncoding.bool).congr (fun b => by cases b <;> rfl)
  exact (hb.ite
    (fp_const _ _ (frameValue G D hDa hD true))
    (fp_const _ _ (frameValue G D hDa hD false))).congr (fun b => by cases b <;> rfl)

theorem fp_wordValue : FP (patternEncoding G).list (encoding G D hDa hD) (wordValue G D hDa hD) :=
  (ListMapMachines.fp_map _ _ _ (fp_multiplierValue G D hDa hD)).comp
    (MaterializedFieldListMachines.fp_product (field G D hDa hD).fieldBasis)

theorem fp_frameWord : FP BitEncoding.bool.list (encoding G D hDa hD) (frameWord G D hDa hD) :=
  (ListMapMachines.fp_map _ _ _ (fp_frameValue G D hDa hD)).comp
    (MaterializedFieldListMachines.fp_product (field G D hDa hD).fieldBasis)

/-- Total finite phase lookup, even on malformed natural tags. -/
def phaseValueField (k : ℕ) : F G D hDa hD :=
  if k=1 then phaseConstant G D hDa hD 1 else
  if k=2 then phaseConstant G D hDa hD 2 else
  if k=3 then phaseConstant G D hDa hD 3 else
  if k=4 then phaseConstant G D hDa hD 4 else 0

theorem fp_phaseValueField : FP BitEncoding.nat (encoding G D hDa hD) (phaseValueField G D hDa hD) := by
  have ht (i : ℕ) := ((fp_id BitEncoding.nat).pair (fp_const BitEncoding.nat BitEncoding.nat i)).comp
    NatListSumMachines.fp_equal
  exact (ht 1).ite (fp_const _ _ (phaseConstant G D hDa hD 1))
    ((ht 2).ite (fp_const _ _ (phaseConstant G D hDa hD 2))
      ((ht 3).ite (fp_const _ _ (phaseConstant G D hDa hD 3))
        ((ht 4).ite (fp_const _ _ (phaseConstant G D hDa hD 4)) (fp_const _ _ 0))))

@[simp] theorem coe_wordValue (rs : List (Pattern G)) :
    (wordValue G D hDa hD rs : ℂ) = (rs.map (multiplier G D)).prod := by
  simp [wordValue,multiplierValue,value,constant,List.map_map,Function.comp_def]

@[simp] theorem coe_frameWord {n : ℕ} (x : Bits n) :
    (frameWord G D hDa hD (List.ofFn x) : ℂ) = D.tensorEntry x := by
  simp [frameWord,frameValue,value,constant,DiagonalUnaryFrame.tensorEntry,List.map_map,Function.comp_def, List.prod_ofFn]

theorem coe_phaseValueField (k : ℕ) (hk : k ≤ 4) :
    (phaseValueField G D hDa hD k : ℂ) = phaseValue k := by
  interval_cases k <;> simp [phaseValueField,phaseConstant,value,constant,phaseValue]

abbrev OutputData := ℕ × (List (Pattern G) × (List Bool × List Bool))
def outputEncoding : BitEncoding (OutputData G) :=
  BitEncoding.nat.prod ((patternEncoding G).list.prod (BitEncoding.bool.list.prod BitEncoding.bool.list))

def output (s : OutputData G) : F G D hDa hD :=
  phaseValueField G D hDa hD s.1 * wordValue G D hDa hD s.2.1 *
    (frameWord G D hDa hD s.2.2.1 / frameWord G D hDa hD s.2.2.2)

theorem fp_output : FP (outputEncoding G) (encoding G D hDa hD) (output G D hDa hD) := by
  let ep := (patternEncoding G).list
  let eb := BitEncoding.bool.list
  let es := ep.prod (eb.prod eb)
  have hs := fp_snd BitEncoding.nat es
  have hk := (fp_fst BitEncoding.nat es).comp (fp_phaseValueField G D hDa hD)
  have hw := (hs.comp (fp_fst ep (eb.prod eb))).comp (fp_wordValue G D hDa hD)
  have hb := hs.comp (fp_snd ep (eb.prod eb))
  have hy := (hb.comp (fp_fst eb eb)).comp (fp_frameWord G D hDa hD)
  have hx := (hb.comp (fp_snd eb eb)).comp (fp_frameWord G D hDa hD)
  have ha := (hk.pair hw).comp (field G D hDa hD).fp_field_multiplication
  have hd := (hy.pair hx).comp (field G D hDa hD).fp_field_division
  exact (ha.pair hd).comp (field G D hDa hD).fp_field_multiplication

theorem coe_output {n : ℕ} (k : ℕ) (hk : k ≤ 4) (rs : List (Pattern G)) (y x : Bits n) :
    (output G D hDa hD (k,rs,List.ofFn y,List.ofFn x) : ℂ) =
      phaseValue k * (rs.map (multiplier G D)).prod * (D.tensorEntry y / D.tensorEntry x) := by
  simp only [output,IntermediateField.coe_mul,IntermediateField.coe_div,
    coe_phaseValueField G D hDa hD k hk,coe_wordValue,coe_frameWord]

end AmplitudeNorm.CliffordAnchorField
