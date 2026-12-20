import AmplitudeNorm.CountingCircuitCode
import PlanarHom.RationalCircuits
import PlanarHom.ListMutationMachines
import PlanarHom.ConditionalMachines
import PlanarHom.ListIndexMachines
import PlanarHom.ListContextMachines
import PlanarHom.ListReverseMachines
import PlanarHom.UnaryNatConversionMachine

/-! Real TM2 subroutines for emitting the reference compiler's raw instructions.
These are local machine primitives; the complete input-to-circuit FP theorem
is not asserted in this module. -/
namespace AmplitudeNorm.CountingCompilerPrimitives
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open RelationalOracle ReversibleBooleanCompiler

abbrev pairNat := BitEncoding.nat.prod BitEncoding.nat
abbrev tripleNat := BitEncoding.nat.prod pairNat

def rawX (t : ℕ) : RawGate := (2,[t])
def rawCX (c t : ℕ) : RawGate := (3,[c,t])
def rawAnd (a b t : ℕ) : RawGate := if a = b then rawCX a t else (1,[a,b,t])

theorem fp_literalList {A B : Type} (ea : BitEncoding A) (eb : BitEncoding B)
    (fs : List (A → B)) (hf : ∀ f ∈ fs, FP ea eb f) :
    FP ea eb.list (fun a => fs.map (fun f => f a)) := by
  induction fs with
  | nil => exact fp_const ea eb.list []
  | cons f fs ih =>
    have hh := hf f (by simp)
    have ht := ih (fun g hg => hf g (by simp [hg]))
    exact (hh.pair ht).comp (ListMutationMachines.fp_cons eb)

theorem fp_rawX : FP BitEncoding.nat rawGateCodec rawX := by
  have hw := fp_literalList BitEncoding.nat BitEncoding.nat [id]
    (by intro f h; simp only [List.mem_singleton] at h; subst f; exact fp_id BitEncoding.nat)
  exact (fp_const _ BitEncoding.nat 2).pair hw

theorem fp_rawCX : FP pairNat rawGateCodec (fun p => rawCX p.1 p.2) := by
  have hw := fp_literalList pairNat BitEncoding.nat [Prod.fst,Prod.snd] (by
    intro f h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact fp_fst _ _
    · exact fp_snd _ _)
  exact (fp_const _ BitEncoding.nat 3).pair hw

theorem fp_natEquality : FP pairNat BitEncoding.bool (fun p => decide (p.1 = p.2)) := by
  exact ((fp_nat_int.prodMap fp_nat_int).comp RationalCircuits.fp_integer_equality).congr
    (fun p => by simp)

theorem fp_rawAnd : FP tripleNat rawGateCodec (fun p => rawAnd p.1 p.2.1 p.2.2) := by
  have ha := fp_fst BitEncoding.nat pairNat
  have hb := (fp_snd BitEncoding.nat pairNat).comp (fp_fst BitEncoding.nat BitEncoding.nat)
  have ht := (fp_snd BitEncoding.nat pairNat).comp (fp_snd BitEncoding.nat BitEncoding.nat)
  have he := (ha.pair hb).comp fp_natEquality
  have hc := (ha.pair ht).comp fp_rawCX
  have hw := fp_literalList tripleNat BitEncoding.nat
    [fun p => p.1, fun p => p.2.1, fun p => p.2.2] (by
      intro f h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact ht)
  exact he.ite hc ((fp_const _ BitEncoding.nat 1).pair hw)

/-- The literal eleven emitted instructions for one shared-register NOR step. -/
def block (start a b : ℕ) : List RawGate :=
  [rawX start, rawCX a start, rawCX b start, rawAnd a b start,
   rawX (start+1), rawCX a (start+1), rawCX b (start+1),
   rawCX b (start+2), rawAnd a b (start+2),
   rawCX a (start+3), rawAnd a b (start+3)]

theorem fp_block : FP tripleNat rawGateCodec.list (fun p => block p.1 p.2.1 p.2.2) := by
  have hs := fp_fst BitEncoding.nat pairNat
  have ha := (fp_snd BitEncoding.nat pairNat).comp (fp_fst BitEncoding.nat BitEncoding.nat)
  have hb := (fp_snd BitEncoding.nat pairNat).comp (fp_snd BitEncoding.nat BitEncoding.nat)
  have hadd (i : ℕ) : FP tripleNat BitEncoding.nat (fun p => p.1+i) :=
    (hs.pair (fp_const _ _ i)).comp BinaryArithmetic.fp_addition
  have hX (i : ℕ) := (hadd i).comp fp_rawX
  have hA (i : ℕ) := (ha.pair (hadd i)).comp fp_rawCX
  have hB (i : ℕ) := (hb.pair (hadd i)).comp fp_rawCX
  have hAnd (i : ℕ) := (ha.pair (hb.pair (hadd i))).comp fp_rawAnd
  have H := fp_literalList tripleNat rawGateCodec
    [fun p => rawX p.1, fun p => rawCX p.2.1 p.1, fun p => rawCX p.2.2 p.1,
     fun p => rawAnd p.2.1 p.2.2 p.1,
     fun p => rawX (p.1+1), fun p => rawCX p.2.1 (p.1+1), fun p => rawCX p.2.2 (p.1+1),
     fun p => rawCX p.2.2 (p.1+2), fun p => rawAnd p.2.1 p.2.2 (p.1+2),
     fun p => rawCX p.2.1 (p.1+3), fun p => rawAnd p.2.1 p.2.2 (p.1+3)] (by
      intro f h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [Function.comp_def] using hX 0
      · simpa [Function.comp_def] using hA 0
      · simpa [Function.comp_def] using hB 0
      · simpa [Function.comp_def] using hAnd 0
      · exact hX 1
      · exact hA 1
      · exact hB 1
      · exact hB 2
      · exact hAnd 2
      · exact hA 3
      · exact hAnd 3)
  exact H

/-- Binary comparisons implement malformed-address zero defaults without any
scan of an exponentially large binary address. -/
def readAddress (zeroAddr start addr : ℕ) : ℕ := if addr < start then addr else zeroAddr

theorem fp_readAddress : FP tripleNat BitEncoding.nat
    (fun p => readAddress p.1 p.2.1 p.2.2) := by
  have hz := fp_fst BitEncoding.nat pairNat
  have hs := (fp_snd BitEncoding.nat pairNat).comp (fp_fst BitEncoding.nat BitEncoding.nat)
  have ha := (fp_snd BitEncoding.nat pairNat).comp (fp_snd BitEncoding.nat BitEncoding.nat)
  exact ((ha.pair hs).comp BinaryArithmetic.fp_comparison).ite ha hz

def safeBlock (p : (ℕ × ℕ) × (ℕ × ℕ)) : List RawGate :=
  block p.1.2 (readAddress p.1.1 p.1.2 p.2.1) (readAddress p.1.1 p.1.2 p.2.2)

theorem fp_safeBlock : FP (pairNat.prod pairNat) rawGateCodec.list safeBlock := by
  have hp := fp_fst pairNat pairNat
  have hq := fp_snd pairNat pairNat
  have hz := hp.comp (fp_fst _ _)
  have hs := hp.comp (fp_snd _ _)
  have ha := hq.comp (fp_fst _ _)
  have hb := hq.comp (fp_snd _ _)
  have hA := (hz.pair (hs.pair ha)).comp fp_readAddress
  have hB := (hz.pair (hs.pair hb)).comp fp_readAddress
  exact (hs.pair (hA.pair hB)).comp fp_block

def gateRaw {n : ℕ} : Gate n → RawGate
  | .flip t => rawX t.val
  | .cx a t _ => rawCX a.val t.val
  | .ccx a b t _ _ _ => (1,[a.val,b.val,t.val])

theorem describe_classical {n : ℕ} (C : Program n) :
    CountingCircuitCode.describe (CountingCircuitCode.classicalCode C) = C.map gateRaw := by
  simp only [CountingCircuitCode.describe, CountingCircuitCode.classicalCode, List.map_map]
  congr 1
  funext g
  cases g <;> rfl

theorem gateRaw_xorAnd {n : ℕ} (a b t : Fin n) (hat : a ≠ t) (hbt : b ≠ t) :
    gateRaw (xorAnd a b t hat hbt) = rawAnd a.val b.val t.val := by
  unfold xorAnd rawAnd
  by_cases h : a = b
  · subst b; simp [gateRaw]
  · have hv : a.val ≠ b.val := fun he => h (Fin.ext he)
    simp [h, hv, gateRaw]

theorem readAddress_val {n : ℕ} (zeroAddr : Fin n) (start : ℕ) (hs : start ≤ n) (a : ℕ) :
    (ReversibleBooleanCompiler.readAddress zeroAddr start hs a).val =
      readAddress zeroAddr.val start a := by
  unfold ReversibleBooleanCompiler.readAddress readAddress
  split_ifs <;> rfl

/-- The machine primitive emits exactly the previously proved physical NOR block. -/
theorem compileStep_raw {n : ℕ} (zeroAddr : Fin n) (start : ℕ)
    (hz : zeroAddr.val < start) (h : start+4 ≤ n) (p : ℕ × ℕ) :
    (compileStep zeroAddr start hz h p).map gateRaw = safeBlock ((zeroAddr.val,start),p) := by
  simp only [compileStep, norBlock, List.map_cons, List.map_nil]
  simp_rw [gateRaw_xorAnd]
  simp only [gateRaw, freshPorts_val, readAddress_val, safeBlock, block]
  rfl

/-- Each gate's index is generated by the genuine zip-with-index machine. -/
def compileRaw (zeroAddr start : ℕ) (gs : PlanarHom.CountingCookLevin.NorGates) : List RawGate :=
  gs.zipIdx.flatMap (fun p => safeBlock ((zeroAddr,start+4*p.2),p.1))

theorem compileRaw_cons (zeroAddr start : ℕ) (p : ℕ × ℕ)
    (gs : PlanarHom.CountingCookLevin.NorGates) :
    compileRaw zeroAddr start (p :: gs) =
      safeBlock ((zeroAddr,start),p) ++ compileRaw zeroAddr (start+4) gs := by
  simp only [compileRaw, List.zipIdx_cons', List.flatMap_cons, List.flatMap_map,
    Nat.mul_zero, Nat.add_zero]
  congr 1
  congr 1
  funext q
  have he : start + 4 * (q.2 + 1) = start + 4 + 4*q.2 := by omega
  simp only [Prod.map, he, id_eq]

theorem compileNor_raw {n : ℕ} (zeroAddr : Fin n) (start : ℕ)
    (gs : PlanarHom.CountingCookLevin.NorGates)
    (hz : zeroAddr.val < start) (h : start+4*gs.length ≤ n) :
    (compileNor zeroAddr start gs hz h).map gateRaw = compileRaw zeroAddr.val start gs := by
  induction gs generalizing start with
  | nil => rfl
  | cons p ps ih =>
    rw [compileNor, List.map_append, compileStep_raw, ih, compileRaw_cons]

theorem fp_indexedBlock : FP (pairNat.prod (pairNat.prod BitEncoding.nat)) rawGateCodec.list
    (fun p => safeBlock ((p.1.1,p.1.2+4*p.2.2),p.2.1)) := by
  have hc := fp_fst pairNat (pairNat.prod BitEncoding.nat)
  have hp := fp_snd pairNat (pairNat.prod BitEncoding.nat)
  have hz := hc.comp (fp_fst _ _)
  have hs := hc.comp (fp_snd _ _)
  have hi := hp.comp (fp_snd _ _)
  have hg := hp.comp (fp_fst _ _)
  have hfour := ((fp_const _ BitEncoding.nat 4).pair hi).comp BinaryArithmetic.fp_multiplication
  have hstart := (hs.pair hfour).comp BinaryArithmetic.fp_addition
  exact ((hz.pair hstart).pair hg).comp fp_safeBlock

/-- A genuine polynomial-time TM2 emits the entire NOR forward program from
binary zero/start addresses and the framed, binary-address NOR gate list. -/
theorem fp_compileRaw : FP (pairNat.prod pairNat.list) rawGateCodec.list
    (fun p => compileRaw p.1.1 p.1.2 p.2) := by
  have hc := fp_fst pairNat pairNat.list
  have hg := (fp_snd pairNat pairNat.list).comp (ListIndexMachines.fp_zipIdx pairNat)
  have hm := ListContextMachines.fp_mapWithContext pairNat (pairNat.prod BitEncoding.nat)
    rawGateCodec.list _ fp_indexedBlock
  have hf := ((hc.pair hg).comp hm).comp (ListFlattenMachines.fp_flatten rawGateCodec)
  exact hf.congr (fun _ => by simp [compileRaw, List.flatMap])

open Counting.CookLevin in
def computed (c : Counting.CookLevin.Instance) : List RawGate :=
  rawX c.arity :: compileRaw (c.arity+1) (c.arity+4) c.gates

def flag (c : Counting.CookLevin.Instance) : ℕ := c.arity+4+4*c.gates.length

def source (c : Counting.CookLevin.Instance) : ℕ := readAddress (c.arity+1) (flag c) c.output

/-- Actual copy and list reversal, including both initialization X gates. -/
def cleanEvaluator (c : Counting.CookLevin.Instance) : List RawGate :=
  computed c ++ [rawCX (source c) (flag c)] ++ (computed c).reverse

theorem computed_raw (c : Counting.CookLevin.Instance) :
    (ReversibleBooleanCompiler.Instance.compute c).map gateRaw = computed c := by
  simp only [ReversibleBooleanCompiler.Instance.compute, List.map_cons, gateRaw,
    ReversibleBooleanCompiler.Instance.trueWire, compileNor_raw,
    ReversibleBooleanCompiler.Instance.zeroWire, computed]

theorem cleanEvaluator_raw (c : Counting.CookLevin.Instance) :
    CountingCircuitCode.describe (CountingCircuitCode.classicalCode
      (ReversibleBooleanCompiler.Instance.cleanEvaluator c)) = cleanEvaluator c := by
  rw [describe_classical]
  simp only [ReversibleBooleanCompiler.Instance.cleanEvaluator, copyUncompute,
    List.map_append, List.map_cons, List.map_nil, List.map_reverse, computed_raw,
    gateRaw, ReversibleBooleanCompiler.Instance.sourceWire,
    ReversibleBooleanCompiler.Instance.flagWire, readAddress_val,
    ReversibleBooleanCompiler.Instance.zeroWire, cleanEvaluator, source, flag]

private theorem fp_arity : FP Counting.CookLevin.Instance.encoding BitEncoding.nat
    Counting.CookLevin.Instance.arity :=
  (fp_fst BitEncoding.unaryNat (pairNat.list.prod BitEncoding.nat)).comp
    UnaryNatConversionMachine.fp_conversion

private theorem fp_gates : FP Counting.CookLevin.Instance.encoding pairNat.list
    Counting.CookLevin.Instance.gates :=
  (fp_snd BitEncoding.unaryNat (pairNat.list.prod BitEncoding.nat)).comp (fp_fst _ _)

private theorem fp_output : FP Counting.CookLevin.Instance.encoding BitEncoding.nat
    Counting.CookLevin.Instance.output :=
  (fp_snd BitEncoding.unaryNat (pairNat.list.prod BitEncoding.nat)).comp (fp_snd _ _)

private theorem fp_arity_add (i : ℕ) : FP Counting.CookLevin.Instance.encoding BitEncoding.nat
    (fun c => c.arity+i) :=
  (fp_arity.pair (fp_const _ _ i)).comp BinaryArithmetic.fp_addition

theorem fp_computed : FP Counting.CookLevin.Instance.encoding rawGateCodec.list computed := by
  have hp := (((fp_arity_add 1).pair (fp_arity_add 4)).pair fp_gates).comp fp_compileRaw
  have hx := fp_arity.comp fp_rawX
  exact (hx.pair hp).comp (ListMutationMachines.fp_cons rawGateCodec)

theorem fp_flag : FP Counting.CookLevin.Instance.encoding BitEncoding.nat flag := by
  have hm := fp_gates.comp (ListCodecMachines.fp_length pairNat)
  have hfour := ((fp_const _ _ 4).pair hm).comp BinaryArithmetic.fp_multiplication
  exact ((fp_arity_add 4).pair hfour).comp BinaryArithmetic.fp_addition

theorem fp_source : FP Counting.CookLevin.Instance.encoding BitEncoding.nat source :=
  ((fp_arity_add 1).pair (fp_flag.pair fp_output)).comp fp_readAddress

/-- Fully discharged genuine-machine compiler for the imported NOR predicate's
clean reversible evaluator, on its original unary-arity/binary-address encoding.
This theorem is about the gate list; adding the shifted-predicate source compiler
and the H/phase/endpoints wrapper is a separate remaining machine theorem. -/
theorem fp_cleanEvaluator : FP Counting.CookLevin.Instance.encoding rawGateCodec.list cleanEvaluator := by
  have hc := (fp_source.pair fp_flag).comp fp_rawCX
  have hs := (hc.pair (fp_const _ rawGateCodec.list [])).comp
    (ListMutationMachines.fp_cons rawGateCodec)
  have hp := (fp_computed.pair hs).comp (ListMutationMachines.fp_append rawGateCodec)
  have hr := fp_computed.comp (ListReverseMachines.fp_reverse rawGateCodec)
  exact (hp.pair hr).comp (ListMutationMachines.fp_append rawGateCodec)

theorem fp_physical_cleanEvaluator : FP Counting.CookLevin.Instance.encoding rawGateCodec.list
    (fun c => CountingCircuitCode.describe (CountingCircuitCode.classicalCode
      (ReversibleBooleanCompiler.Instance.cleanEvaluator c))) :=
  fp_cleanEvaluator.congr (fun c => (cleanEvaluator_raw c).symm)

end AmplitudeNorm.CountingCompilerPrimitives
