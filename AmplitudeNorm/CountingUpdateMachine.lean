import AmplitudeNorm.CountingFloorMachine
import AmplitudeNorm.CountingRecoveryMachine
import PlanarHom.ConditionalMachines
import PlanarHom.ListDecompositionMachines

namespace AmplitudeNorm.CountingUpdateMachine
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.ArithmeticCircuitPrimitives PlanarHom.RationalCircuits
open AmplitudeNorm.CountingRecovery AmplitudeNorm.CountingRecoveryMachine
open AmplitudeNorm.CountingFloorMachine

theorem fp_negative : FP BitEncoding.int BitEncoding.bool (fun z : ℤ => decide (z < 0)) := by
  exact (fp_int_parts.comp (fp_fst BitEncoding.bool BitEncoding.nat)).congr
    (fun z => by cases z <;> simp [intParts])

theorem fp_lt : FP (BitEncoding.int.prod BitEncoding.int) BitEncoding.bool
    (fun p : ℤ × ℤ => decide (p.1 < p.2)) := by
  exact (fp_integer_subtraction.comp fp_negative).congr (fun p => by simp [sub_neg])

theorem fp_max : FP (BitEncoding.int.prod BitEncoding.int) BitEncoding.int
    (fun p : ℤ × ℤ => max p.1 p.2) := by
  exact (fp_lt.ite (fp_snd _ _) (fp_fst _ _)).congr (fun p => by
    split_ifs with h
    · exact (max_eq_right (le_of_lt h)).symm
    · exact (max_eq_left (le_of_not_gt h)).symm)

theorem fp_min : FP (BitEncoding.int.prod BitEncoding.int) BitEncoding.int
    (fun p : ℤ × ℤ => min p.1 p.2) := by
  exact (fp_lt.ite (fp_fst _ _) (fp_snd _ _)).congr (fun p => by
    split_ifs with h
    · exact (min_eq_left (le_of_lt h)).symm
    · exact (min_eq_right (le_of_not_gt h)).symm)

def updateCodec := intervalCodec.prod BitEncoding.rat

theorem fp_shift : FP intervalCodec BitEncoding.int shift := by
  have l := fp_fst BitEncoding.int BitEncoding.int
  have u := fp_snd BitEncoding.int BitEncoding.int
  exact (l.pair ((u.pair l).comp fp_integer_subtraction)).comp fp_integer_subtraction

theorem fp_lower : FP updateCodec BitEncoding.rat (fun p : Interval × ℚ => lower p.1 p.2) := by
  have k := ((fp_fst intervalCodec BitEncoding.rat).comp fp_shift).comp fp_int_rat
  have r := fp_snd intervalCodec BitEncoding.rat
  have scaled := (r.pair (fp_const updateCodec BitEncoding.rat (17/16))).comp fp_rational_division
  exact (((k.pair scaled).comp fp_rational_addition).pair
    (fp_const updateCodec BitEncoding.rat (1/64))).comp fp_rational_subtraction

theorem fp_upper : FP updateCodec BitEncoding.rat (fun p : Interval × ℚ => upper p.1 p.2) := by
  have k := ((fp_fst intervalCodec BitEncoding.rat).comp fp_shift).comp fp_int_rat
  have r := fp_snd intervalCodec BitEncoding.rat
  have scaled := ((fp_const updateCodec BitEncoding.rat (17/16)).pair r).comp
    PlanarHom.BinaryArithmetic.fp_rational_multiplication
  exact (((k.pair scaled).comp fp_rational_addition).pair
    (fp_const updateCodec BitEncoding.rat (1/64))).comp fp_rational_addition

/-- Fully compiled deterministic update arithmetic. Floor, ceiling, comparison,
intersection and rational operations are composed from real finite machines. -/
theorem fp_update : FP updateCodec intervalCodec (fun p : Interval × ℚ => update p.1 p.2) := by
  have old := fp_fst intervalCodec BitEncoding.rat
  have l := old.comp (fp_fst BitEncoding.int BitEncoding.int)
  have u := old.comp (fp_snd BitEncoding.int BitEncoding.int)
  exact ((l.pair (fp_lower.comp fp_ceil)).comp fp_max).pair
    ((u.pair (fp_upper.comp fp_floor)).comp fp_min)

/-- The real query stage returns the retained interval and a singleton answer
list. Decode its first rational through the existing list machine, then perform
the proved local update. This is the postprocessor needed by oracle composition. -/
theorem fp_answer_update : FP (intervalCodec.prod BitEncoding.rat.list) intervalCodec
    (fun p : Interval × List ℚ => update p.1 (p.2.headD 0)) := by
  have old := fp_fst intervalCodec BitEncoding.rat.list
  have answer := (fp_snd intervalCodec BitEncoding.rat.list).comp
    (PlanarHom.ListDecompositionMachines.fp_headD BitEncoding.rat 0)
  exact (old.pair answer).comp fp_update

end AmplitudeNorm.CountingUpdateMachine
