import AmplitudeNorm.ShiftedCountingSource

/-! Real finite-machine assembly of the entire NOR selector predicate, including
its input-dependent comparator. The inherited instance arity is encoded unary. -/
namespace AmplitudeNorm.ShiftedCountingSourceMachine
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open CountingCompilerPrimitives Counting.CookLevin PlanarHom.CountingCookLevin
open ShiftedCountingPredicate (shiftAddress relocate baseLength formulaOutput selectorTemplate)
open ShiftedCountingSource

abbrev sourceEncoding := Instance.encoding.prod BitEncoding.nat

 theorem fp_shiftAddress : FP pairNat BitEncoding.nat (fun p => shiftAddress p.1 p.2) := by
  have hn := fp_fst BitEncoding.nat BitEncoding.nat
  have ha := fp_snd BitEncoding.nat BitEncoding.nat
  have hcmp := (ha.pair hn).comp BinaryArithmetic.fp_comparison
  have hsucc := (ha.pair (fp_const _ _ 1)).comp BinaryArithmetic.fp_addition
  exact hcmp.ite ha hsucc

 theorem fp_relocate : FP (BitEncoding.nat.prod pairNat.list) pairNat.list
    (fun p => relocate p.1 p.2) := by
  have hn := fp_fst BitEncoding.nat pairNat
  have hp := fp_snd BitEncoding.nat pairNat
  have ha := hp.comp (fp_fst _ _)
  have hb := hp.comp (fp_snd _ _)
  exact ListContextMachines.fp_mapWithContext BitEncoding.nat pairNat pairNat _
    (((hn.pair ha).comp fp_shiftAddress).pair ((hn.pair hb).comp fp_shiftAddress))

 theorem fp_instance : FP sourceEncoding Instance.encoding (fun p => p.1) := fp_fst _ _
 theorem fp_threshold : FP sourceEncoding BitEncoding.nat (fun p => p.2) := fp_snd _ _
 theorem fp_arityUnary : FP sourceEncoding BitEncoding.unaryNat (fun p => p.1.arity) :=
  fp_instance.comp (fp_fst _ _)
 theorem fp_arityBinary : FP sourceEncoding BitEncoding.nat (fun p => p.1.arity) :=
  fp_arityUnary.comp UnaryNatConversionMachine.fp_conversion
 theorem fp_gates : FP sourceEncoding pairNat.list (fun p => p.1.gates) :=
  fp_instance.comp ((fp_snd _ _).comp (fp_fst _ _))
 theorem fp_output : FP sourceEncoding BitEncoding.nat (fun p => p.1.output) :=
  fp_instance.comp ((fp_snd _ _).comp (fp_snd _ _))

 theorem fp_arityAdd (t : ℕ) : FP sourceEncoding BitEncoding.nat (fun p => p.1.arity+t) :=
  (fp_arityBinary.pair (fp_const _ _ t)).comp BinaryArithmetic.fp_addition

 theorem fp_fourGates : FP sourceEncoding BitEncoding.nat (fun p => 4*p.1.gates.length) :=
  ((fp_const _ _ 4).pair (fp_gates.comp (ListCodecMachines.fp_length pairNat))).comp
    BinaryArithmetic.fp_multiplication

 theorem fp_baseLength : FP sourceEncoding BitEncoding.nat (fun p => baseLength p.1) :=
  ((fp_arityAdd 5).pair fp_fourGates).comp BinaryArithmetic.fp_addition

 theorem fp_formulaOutput : FP sourceEncoding BitEncoding.nat (fun p => formulaOutput p.1) := by
  have hbound := ((fp_arityAdd 4).pair fp_fourGates).comp BinaryArithmetic.fp_addition
  have hcmp := (fp_output.pair hbound).comp BinaryArithmetic.fp_comparison
  have hs := (fp_arityBinary.pair fp_output).comp fp_shiftAddress
  exact hcmp.ite hs (fp_arityAdd 2)

 theorem fp_comparatorArguments : FP sourceEncoding CountingFixedComparatorMachine.sourceEncoding
    (fun p => (p.1.arity,p.2,baseLength p.1,p.1.arity+2)) :=
  fp_arityUnary.pair (fp_threshold.pair (fp_baseLength.pair (fp_arityAdd 2)))

 theorem fp_comparatorGates : FP sourceEncoding pairNat.list (fun p => (comparator p.1 p.2).gates) :=
  fp_comparatorArguments.comp CountingFixedComparatorMachine.fp_emitGates

 theorem fp_comparatorOutput : FP sourceEncoding BitEncoding.nat (fun p => (comparator p.1 p.2).output) :=
  fp_comparatorArguments.comp CountingFixedComparatorMachine.fp_emitOutput

 theorem fp_nextLength : FP sourceEncoding BitEncoding.nat (fun p => nextLength p.1 p.2) := by
  have hm := fp_comparatorGates.comp (ListCodecMachines.fp_length pairNat)
  have hm4 := ((fp_const _ _ 4).pair hm).comp BinaryArithmetic.fp_multiplication
  exact (fp_baseLength.pair hm4).comp BinaryArithmetic.fp_addition

 theorem fp_selectorArguments : FP sourceEncoding (templateInputEncoding 3)
    (fun p => (nextLength p.1 p.2, selectorAddresses p.1 p.2)) := by
  have hv : FP sourceEncoding (BitEncoding.nat.vector 3)
      (fun p => selectorAddresses p.1 p.2) := by
    apply FixedVectorMachines.fp_assemble
    intro i
    fin_cases i
    · exact fp_arityBinary
    · exact fp_formulaOutput
    · exact fp_comparatorOutput
  exact fp_nextLength.pair hv

/-- Full source compilation, not a promise that an evaluator can be implemented. -/
 theorem fp_shifted : FP sourceEncoding Instance.encoding (fun p => shifted p.1 p.2) := by
  have hn := (fp_arityUnary.pair (fp_const _ BitEncoding.unaryNat 1)).comp UnaryPolynomialMachines.fp_add
  have hbase := (fp_arityBinary.pair fp_gates).comp fp_relocate
  have hcmp := (hbase.pair fp_comparatorGates).comp (ListMutationMachines.fp_append pairNat)
  have hselector := fp_selectorArguments.comp selectorTemplate.fp_emit
  have hall := (hcmp.pair hselector).comp (ListMutationMachines.fp_append pairNat)
  have hout := fp_selectorArguments.comp selectorTemplate.fp_output
  exact hn.pair (hall.pair hout)

end AmplitudeNorm.ShiftedCountingSourceMachine
