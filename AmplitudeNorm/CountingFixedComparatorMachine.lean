import AmplitudeNorm.CountingFixedComparator
import AmplitudeNorm.CountingCircuitWrapperMachine
import PlanarHom.CountingCookLevinInitialMachines

/-! Genuine finite TM2 source compiler for the fixed-width NOR comparator.
The bit width is unary and the threshold and all references are binary. -/
namespace AmplitudeNorm.CountingFixedComparatorMachine
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open CountingCompilerPrimitives CountingFixedComparator Counting.CookLevin
open PlanarHom.CountingCookLevin

/-- Source is `(unary width, binary threshold, binary start, binary zero wire)`. -/
abbrev sourceEncoding := BitEncoding.unaryNat.prod (BitEncoding.nat.prod pairNat)
abbrev Source := ℕ × (ℕ × (ℕ × ℕ))

 theorem fp_output : FP tripleNat BitEncoding.nat (fun p => output p.1 p.2.1 p.2.2) := by
  have hs := fp_fst BitEncoding.nat pairNat
  have hrest := fp_snd BitEncoding.nat pairNat
  have hz := hrest.comp (fp_fst _ _)
  have hn := hrest.comp (fp_snd _ _)
  have hm := (hn.pair (fp_const _ _ 1)).comp BinaryArithmetic.fp_subtraction
  have hm92 := ((fp_const _ _ 92).pair hm).comp BinaryArithmetic.fp_multiplication
  have hadd := (hs.pair hm92).comp BinaryArithmetic.fp_addition
  have hresult := (hadd.pair (fp_const _ _ 88)).comp BinaryArithmetic.fp_addition
  exact (hn.comp RationalCircuits.fp_nat_isZero).ite hz hresult

 theorem fp_encodeNat : FP BitEncoding.nat BitEncoding.bits Computability.encodeNat :=
  fp_code_view _ _ _ (fun _ => rfl)

 theorem fp_indexedBlock : FP (sourceEncoding.prod BitEncoding.nat) pairNat.list
    (fun p => block (readBit (Computability.encodeNat p.1.2.1) p.2)
      (p.1.2.2.1+92*p.2) (p.1.1-1-p.2) (output p.1.2.2.1 p.1.2.2.2 p.2)) := by
  let ein := sourceEncoding.prod BitEncoding.nat
  have hc := fp_fst sourceEncoding BitEncoding.nat
  have hi := fp_snd sourceEncoding BitEncoding.nat
  have hn := (hc.comp (fp_fst _ _)).comp UnaryNatConversionMachine.fp_conversion
  have hr := hc.comp (fp_snd _ _)
  have hk := hr.comp (fp_fst _ _)
  have hsz := hr.comp (fp_snd _ _)
  have hs := hsz.comp (fp_fst _ _)
  have hz := hsz.comp (fp_snd _ _)
  have hbit := ((hk.comp fp_encodeNat).pair hi).comp fp_rawBitAt
  have hpred : FP ein BitEncoding.bool
      (fun p => decide (readBit (Computability.encodeNat p.1.2.1) p.2 = true)) :=
    hbit.congr (fun p => by dsimp; exact Bool.decide_eq_true.symm)
  have hoffset := ((fp_const ein BitEncoding.nat 92).pair hi).comp BinaryArithmetic.fp_multiplication
  have hstart := (hs.pair hoffset).comp BinaryArithmetic.fp_addition
  have hn1 := (hn.pair (fp_const _ _ 1)).comp BinaryArithmetic.fp_subtraction
  have ha := (hn1.pair hi).comp BinaryArithmetic.fp_subtraction
  have hp := (hs.pair (hz.pair hi)).comp fp_output
  have hv : FP ein (BitEncoding.nat.vector 2)
      (fun p => ![p.1.1-1-p.2, output p.1.2.2.1 p.1.2.2.2 p.2]) := by
    apply FixedVectorMachines.fp_assemble
    intro i
    fin_cases i
    · exact ha
    · exact hp
  have hargs := hstart.pair hv
  exact (hpred.ite (hargs.comp ((CountingComparator.template true).fp_regularBlock 23))
    (hargs.comp ((CountingComparator.template false).fp_regularBlock 23))).congr (fun p => by
      dsimp only [Function.comp_def, Prod.fst, Prod.snd]
      cases hb : readBit (Computability.encodeNat p.1.2.1) p.2 <;>
        simp [CountingFixedComparator.block])

 theorem fp_chain : FP sourceEncoding pairNat.list (fun p =>
    chain p.1 p.2.2.1 p.2.2.2 (fun i => p.1-1-i) (Computability.encodeNat p.2.1)) := by
  have hn := fp_fst BitEncoding.unaryNat (BitEncoding.nat.prod pairNat)
  have hrange := hn.comp CountingCircuitWrapperMachine.fp_ascendingRange
  have hm := ((fp_id sourceEncoding).pair hrange).comp
    (ListContextMachines.fp_mapWithContext sourceEncoding BitEncoding.nat pairNat.list
      _ fp_indexedBlock)
  exact (hm.comp (ListFlattenMachines.fp_flatten pairNat)).congr
    (fun p => by simp [chain, List.flatMap])

 theorem fp_overflow : FP sourceEncoding BitEncoding.bool
    (fun p => decide (p.1 < (Computability.encodeNat p.2.1).length)) := by
  have hn := (fp_fst BitEncoding.unaryNat (BitEncoding.nat.prod pairNat)).comp
    UnaryNatConversionMachine.fp_conversion
  have hk := (fp_snd BitEncoding.unaryNat (BitEncoding.nat.prod pairNat)).comp
    (fp_fst _ _)
  have hb := hk.comp fp_encodeNat
  have hl : FP BitEncoding.bits BitEncoding.unaryNat List.length :=
    ⟨InputLengthMachine.computer BitEncoding.bits⟩
  have hlength := (hb.comp hl).comp UnaryNatConversionMachine.fp_conversion
  exact (hn.pair hlength).comp BinaryArithmetic.fp_comparison

 theorem fp_emitGates : FP sourceEncoding pairNat.list
    (fun p => (emit p.1 p.2.1 p.2.2.1 p.2.2.2).gates) := by
  have hz := ((fp_snd BitEncoding.unaryNat (BitEncoding.nat.prod pairNat)).comp
    (fp_snd _ _)).comp (fp_snd _ _)
  have hpair := hz.pair hz
  have hsingle := (hpair.pair (fp_const _ pairNat.list [])).comp (ListMutationMachines.fp_cons pairNat)
  exact (fp_overflow.ite hsingle fp_chain).congr (fun p => by
    simp only [emit]; split_ifs <;> rfl)

 theorem fp_emitOutput : FP sourceEncoding BitEncoding.nat
    (fun p => (emit p.1 p.2.1 p.2.2.1 p.2.2.2).output) := by
  have hn := (fp_fst BitEncoding.unaryNat (BitEncoding.nat.prod pairNat)).comp
    UnaryNatConversionMachine.fp_conversion
  have hsz := (fp_snd BitEncoding.unaryNat (BitEncoding.nat.prod pairNat)).comp (fp_snd _ _)
  have hs := hsz.comp (fp_fst _ _)
  have hz := hsz.comp (fp_snd _ _)
  exact (fp_overflow.ite hs ((hs.pair (hz.pair hn)).comp fp_output)).congr (fun p => by
    simp only [emit]; split_ifs <;> rfl)

end AmplitudeNorm.CountingFixedComparatorMachine
