import AmplitudeNorm.CountingCompilerPrimitives
import PlanarHom.UnaryRangeMachines
import PlanarHom.UnaryPolynomialMachines
import PlanarHom.ListUnaryLengthMachine

/-! Finite-machine H, phase and boundary operations for the clean NOR compiler. -/
namespace AmplitudeNorm.CountingCircuitWrapperMachine
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open RelationalOracle CountingCompilerPrimitives

/-- Ordered H gates on the first n wires. -/
def hGates (n : ℕ) : List RawGate := (List.range n).map (fun i => (0,[i]))
def zGates (wire : ℕ) (phase : Bool) : List RawGate := if phase then [(4,[wire])] else []

def width (d : Counting.CookLevin.Instance) : ℕ := d.arity+4+4*d.gates.length+1

def rawReference (d : Counting.CookLevin.Instance) (phase : Bool) : RawInstance :=
  (width d,
   hGates d.arity ++ (cleanEvaluator d ++ zGates (d.arity-1) phase) ++ hGates d.arity,
   List.replicate (width d) false, List.replicate (width d-1) false ++ [true])

open CountingCircuitCode in
theorem describe_embed_preserve {m n : ℕ} (e : Fin m ↪ Fin n)
    (he : ∀ i, (e i).val = i.val) (C : Code m) :
    describe (embed e C) = describe C := by
  simp only [describe, embed, List.map_map]
  congr 1
  funext g
  change (g.gate.val, List.ofFn (fun j => (e (g.wires j)).val)) = _
  simp only [he]

open CountingCircuitCode in
theorem describe_hLayer (n : ℕ) : describe (hLayer n) = hGates n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change describe (embed (CircuitTensor.left n 1) (hLayer n) ++
      embed (CircuitTensor.right n 1) singleH) = _
    rw [show ∀ {w : ℕ} (C D : Code w), describe (C ++ D) = describe C ++ describe D from
      fun C D => List.map_append]
    rw [describe_embed_preserve _ (fun _ => rfl), ih]
    have hs : describe (embed (CircuitTensor.right n 1) singleH) = [(0,[n])] := rfl
    rw [hs]
    simp [hGates, List.range_succ]

open CountingCircuitCode in
theorem describe_inputH (d : Counting.CookLevin.Instance) :
    describe (embed (inputPorts d) (hLayer d.arity)) = hGates d.arity := by
  rw [describe_embed_preserve _ (fun _ => rfl), describe_hLayer]

open CountingCircuitCode in
theorem describe_phase {n : ℕ} (wire : Fin n) (phase : Bool) :
    describe (phaseCode wire phase) = zGates wire.val phase := by
  cases phase <;> rfl

theorem outputBits_list (c : Counting.CookLevin.Instance) (k : ℤ) :
    List.ofFn (CountingCircuitCode.outputBits c k) =
      List.replicate (width (ShiftedCountingPredicate.shifted c k.natAbs)-1) false ++ [true] := by
  let d := ShiftedCountingPredicate.shifted c k.natAbs
  let m := d.arity+4+4*d.gates.length
  change List.ofFn (Function.update (fun _ : Fin (m+1) => false) (Fin.last m) true) =
    List.replicate ((m+1)-1) false ++ [true]
  rw [List.ofFn_succ']
  simp

/-- The untyped wrapper is exactly the previously proved reference compiler,
including all initial and final boundary bits. -/
theorem rawReference_eq (c : Counting.CookLevin.Instance) (k : ℤ) :
    rawReference (ShiftedCountingPredicate.shifted c k.natAbs) (decide (0 < k)) =
      CountingCircuitCode.rawInstance c k := by
  unfold rawReference CountingCircuitCode.rawInstance
  apply Prod.ext
  · rfl
  apply Prod.ext
  · simp only [CountingCircuitCode.circuit, CountingCircuitCode.reference,
      CountingCircuitCode.describe, List.map_append]
    change hGates _ ++ (cleanEvaluator _ ++ zGates _ _) ++ hGates _ =
      CountingCircuitCode.describe (CountingCircuitCode.embed _ (CountingCircuitCode.hLayer _)) ++
      (CountingCircuitCode.describe (CountingCircuitCode.classicalCode _) ++
        CountingCircuitCode.describe (CountingCircuitCode.phaseCode _ _)) ++
      CountingCircuitCode.describe (CountingCircuitCode.embed _ (CountingCircuitCode.hLayer _))
    rw [describe_inputH, CountingCompilerPrimitives.cleanEvaluator_raw,
      describe_phase]
    rfl
  apply Prod.ext
  · change List.replicate (width (ShiftedCountingPredicate.shifted c k.natAbs)) false =
      List.ofFn (fun _ : Fin (width (ShiftedCountingPredicate.shifted c k.natAbs)) => false)
    simp
  · exact (outputBits_list c k).symm

theorem fp_ascendingRange : FP BitEncoding.unaryNat BitEncoding.nat.list List.range :=
  (UnaryRangeMachines.fp_range.comp (ListReverseMachines.fp_reverse BitEncoding.nat)).congr
    (fun _ => List.reverse_reverse _)

theorem fp_wireGate (tag : ℕ) : FP BitEncoding.nat rawGateCodec (fun i => (tag,[i])) := by
  have hw := fp_literalList BitEncoding.nat BitEncoding.nat [id]
    (by intro f h; simp only [List.mem_singleton] at h; subst f; exact fp_id _)
  exact (fp_const _ BitEncoding.nat tag).pair hw

theorem fp_hGates : FP BitEncoding.unaryNat rawGateCodec.list hGates :=
  fp_ascendingRange.comp (ListMapMachines.fp_map BitEncoding.nat rawGateCodec _ (fp_wireGate 0))

theorem fp_zeroBits : FP BitEncoding.unaryNat BitEncoding.bool.list
    (fun n => List.replicate n false) := by
  have h := fp_ascendingRange.comp (ListMapMachines.fp_map BitEncoding.nat BitEncoding.bool
    (fun _ => false) (fp_const _ _ false))
  exact h.congr (fun n => by simp)

abbrev sourceEncoding := Counting.CookLevin.Instance.encoding.prod BitEncoding.bool

private theorem fp_instance : FP sourceEncoding Counting.CookLevin.Instance.encoding
    (fun p => p.1) := fp_fst _ _
private theorem fp_phase : FP sourceEncoding BitEncoding.bool (fun p => p.2) := fp_snd _ _
private theorem fp_arityUnary : FP sourceEncoding BitEncoding.unaryNat (fun p => p.1.arity) :=
  fp_instance.comp (fp_fst BitEncoding.unaryNat (pairNat.list.prod BitEncoding.nat))
private theorem fp_arityBinary : FP sourceEncoding BitEncoding.nat (fun p => p.1.arity) :=
  fp_arityUnary.comp UnaryNatConversionMachine.fp_conversion
private theorem fp_gates : FP sourceEncoding pairNat.list (fun p => p.1.gates) :=
  fp_instance.comp ((fp_snd BitEncoding.unaryNat (pairNat.list.prod BitEncoding.nat)).comp
    (fp_fst _ _))

/-- Width is expanded only after computing it in the honest unary encoding. -/
theorem fp_widthUnary : FP sourceEncoding BitEncoding.unaryNat (fun p => width p.1) := by
  have hm := fp_gates.comp (ListUnaryLengthMachine.fp_length pairNat)
  have hn4 := (fp_arityUnary.pair (fp_const _ _ 4)).comp UnaryPolynomialMachines.fp_add
  have hm4 := ((fp_const _ _ 4).pair hm).comp UnaryPolynomialMachines.fp_mul
  have hsum := (hn4.pair hm4).comp UnaryPolynomialMachines.fp_add
  exact (hsum.pair (fp_const _ _ 1)).comp UnaryPolynomialMachines.fp_add

private theorem fp_flagUnary : FP sourceEncoding BitEncoding.unaryNat (fun p => width p.1-1) := by
  have hm := fp_gates.comp (ListUnaryLengthMachine.fp_length pairNat)
  have hn4 := (fp_arityUnary.pair (fp_const _ _ 4)).comp UnaryPolynomialMachines.fp_add
  have hm4 := ((fp_const _ _ 4).pair hm).comp UnaryPolynomialMachines.fp_mul
  exact ((hn4.pair hm4).comp UnaryPolynomialMachines.fp_add).congr
    (fun p => by simp [width])

theorem fp_zGates : FP sourceEncoding rawGateCodec.list (fun p => zGates (p.1.arity-1) p.2) := by
  have hs := (fp_arityBinary.pair (fp_const _ _ 1)).comp BinaryArithmetic.fp_subtraction
  have hz := hs.comp (fp_wireGate 4)
  have hlist := (hz.pair (fp_const _ rawGateCodec.list [])).comp (ListMutationMachines.fp_cons rawGateCodec)
  have hp : FP sourceEncoding BitEncoding.bool (fun p => decide (p.2 = true)) :=
    fp_phase.congr (fun p => by simp)
  exact hp.ite hlist (fp_const _ _ [])

/-- A real TM2 writes every H/Z gate, the clean evaluator, the width and both
full endpoint words. No polynomial output-length assumption is supplied. -/
theorem fp_rawReference : FP sourceEncoding rawInstanceCodec (fun p => rawReference p.1 p.2) := by
  have hh := fp_arityUnary.comp fp_hGates
  have he := fp_instance.comp fp_cleanEvaluator
  have hmiddle := (he.pair fp_zGates).comp (ListMutationMachines.fp_append rawGateCodec)
  have hfirst := (hh.pair hmiddle).comp (ListMutationMachines.fp_append rawGateCodec)
  have hgates := (hfirst.pair hh).comp (ListMutationMachines.fp_append rawGateCodec)
  have hwidth := fp_widthUnary.comp UnaryNatConversionMachine.fp_conversion
  have hin := fp_widthUnary.comp fp_zeroBits
  have hz := fp_flagUnary.comp fp_zeroBits
  have hout := (hz.pair (fp_const _ BitEncoding.bool.list [true])).comp
    (ListMutationMachines.fp_append BitEncoding.bool)
  exact hwidth.pair (hgates.pair (hin.pair hout))

end AmplitudeNorm.CountingCircuitWrapperMachine
