import PlanarHom.RationalCircuits
import Mathlib.Data.Rat.Floor

namespace AmplitudeNorm.CountingFloorMachine
open PlanarHom.Complexity PlanarHom.ArithmeticCircuitPrimitives
open PlanarHom.Complexity.PairProjectionMachines PlanarHom.BinaryArithmetic PlanarHom.RationalCircuits

/-- Signed-index division preserves the negative-successor convention, so no
unbounded sign branch or subtraction correction is hidden in the machine. -/
theorem floor_formula (q : ℚ) :
    signedIndex (intParts q.num).1 ((intParts q.num).2 / q.den) = ⌊q⌋ := by
  rw [Rat.floor_def']
  have hd := q.den_pos
  generalize he : q.num = z
  cases z with
  | ofNat n => simp [intParts, signedIndex, Int.natCast_ediv]
  | negSucc n =>
    simp only [intParts, signedIndex, if_true]
    rw [Int.negSucc_ediv n (by exact_mod_cast hd)]
    simp [Int.negSucc_eq, Int.natCast_ediv]
    rfl

/-- Genuine polynomial-time rational floor from canonical numerator/denominator
projections, binary natural division, and signed-index reconstruction. -/
theorem fp_floor : FP BitEncoding.rat BitEncoding.int (fun q : ℚ => ⌊q⌋) := by
  have hp := fp_rat_num.comp fp_int_parts
  have hs := hp.comp (fp_fst BitEncoding.bool BitEncoding.nat)
  have hn := hp.comp (fp_snd BitEncoding.bool BitEncoding.nat)
  have hd := ((hn.pair fp_rat_den).comp fp_division).comp
    (fp_fst BitEncoding.nat BitEncoding.nat)
  exact ((hs.pair hd).comp fp_parts_int).congr floor_formula

theorem fp_ceil : FP BitEncoding.rat BitEncoding.int (fun q : ℚ => ⌈q⌉) := by
  exact ((fp_rational_negation.comp fp_floor).comp fp_integer_negation).congr
    (fun q => by simp [Int.floor_neg])

end AmplitudeNorm.CountingFloorMachine
