import AmplitudeNorm.ContextualCountingInitialization
import PlanarHom.BoundedUnaryMachines
import PlanarHom.UnaryNatConversionMachine
import PlanarHom.RationalCircuits

/-!
# A uniform dyadic estimate for roots of rational numbers

For an integer with binary length L, the dyadic estimate has exponent
⌊L/t⌋. Its unary expansion is bounded by L. Taking the quotient of the
estimates for the numerator and denominator gives a factor of four for
every positive degree, with a single machine for all degrees.
-/
namespace AmplitudeNorm.Amplification
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.ArithmeticCircuitPrimitives PlanarHom.BinaryArithmetic PlanarHom.RationalCircuits

private def rootScale (t n : ℕ) : ℚ := 2 ^ (n.size / t)

/-- Estimate the positive t-th root using only the two binary lengths. -/
def coarseRoot (t : ℕ) (z : ℚ) : ℚ :=
  rootScale t z.num.natAbs / rootScale t z.den

private theorem fp_rootScale :
    FP (BitEncoding.unaryNat.prod BitEncoding.nat) BitEncoding.rat
      (fun p => rootScale p.1 p.2) := by
  have hsize : FP BitEncoding.nat BitEncoding.unaryNat Nat.size :=
    (show FP BitEncoding.nat BitEncoding.unaryNat
        (fun n => (BitEncoding.nat.encode n).length) from
      ⟨InputLengthMachine.computer BitEncoding.nat⟩).congr encodeNat_length
  have hl := (fp_snd BitEncoding.unaryNat BitEncoding.nat).comp hsize
  have ht := (fp_fst BitEncoding.unaryNat BitEncoding.nat).comp
    UnaryNatConversionMachine.fp_conversion
  have hq := (((hl.comp UnaryNatConversionMachine.fp_conversion).pair ht).comp
    fp_division).comp (fp_fst BitEncoding.nat BitEncoding.nat)
  have hmin : FP (BitEncoding.unaryNat.prod BitEncoding.nat) BitEncoding.unaryNat
      (fun p => min p.1 p.2) := ⟨BoundedUnaryMachines.computer⟩
  have he : FP (BitEncoding.unaryNat.prod BitEncoding.nat) BitEncoding.unaryNat
      (fun p => p.2.size / p.1) :=
    ((hl.pair hq).comp hmin).congr (fun p => min_eq_right (Nat.div_le_self _ _))
  exact (((he.comp ContextualCountingInitialization.fp_powTwo).comp fp_nat_int).comp
    fp_int_rat).congr (fun p => by simp [rootScale])

/-- Polynomial time in the unary degree and the canonical binary rational code. -/
theorem fp_coarseRoot :
    FP (BitEncoding.unaryNat.prod BitEncoding.rat) BitEncoding.rat
      (fun p => coarseRoot p.1 p.2) := by
  have ht := fp_fst BitEncoding.unaryNat BitEncoding.rat
  have hz := fp_snd BitEncoding.unaryNat BitEncoding.rat
  have hn := (ht.pair ((hz.comp fp_rat_num).comp fp_int_natAbs)).comp fp_rootScale
  have hd := (ht.pair (hz.comp fp_rat_den)).comp fp_rootScale
  exact (hn.pair hd).comp fp_rational_division

private theorem rootScale_bounds (t n : ℕ) (ht : 0 < t) (hn : 0 < n) :
    ((rootScale t n : ℝ) / 2) ^ t ≤ (n : ℝ) ∧
    (n : ℝ) ≤ (2 * (rootScale t n : ℝ)) ^ t := by
  have hsize := Nat.size_pos.mpr hn
  have hlo : 2 ^ (n.size / t * t) ≤ n * 2 ^ t := by
    calc
      _ ≤ 2 ^ (n.size - 1 + t) :=
        Nat.pow_le_pow_right (by decide) ((Nat.div_mul_le_self _ _).trans (by omega))
      _ = 2 ^ (n.size - 1) * 2 ^ t := pow_add _ _ _
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.lt_size.mp (by omega))
  have hhi : n ≤ 2 ^ (t + n.size / t * t) := by
    apply (Nat.lt_size_self n).le.trans
    apply Nat.pow_le_pow_right (by decide)
    have h := Nat.lt_mul_div_succ n.size ht
    rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul] at h
    omega
  simp only [rootScale, Rat.cast_pow, Rat.cast_ofNat, div_pow, mul_pow, ← pow_mul]
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    exact_mod_cast hlo
  · rw [← pow_add]
    exact_mod_cast hhi

/-- The estimate is within a factor of four, expressed without irrational roots. -/
theorem coarseRoot_bounds (t : ℕ) (z : ℚ) (ht : 0 < t) (hz : 0 < z) :
    0 < coarseRoot t z ∧ ((coarseRoot t z : ℝ) / 4) ^ t ≤ (z : ℝ) ∧
      (z : ℝ) ≤ (4 * (coarseRoot t z : ℝ)) ^ t := by
  have hn := Rat.num_pos.mpr hz
  have hnum := rootScale_bounds t z.num.natAbs ht (Int.natAbs_pos.mpr hn.ne')
  have hden := rootScale_bounds t z.den ht z.den_pos
  have he : (z : ℝ) = (z.num.natAbs : ℝ) / z.den := by
    rw [Rat.cast_def, ← Int.cast_natCast z.num.natAbs, Int.natCast_natAbs, abs_of_pos hn]
  have hd : (0 : ℝ) < rootScale t z.den := by
    unfold rootScale
    positivity
  have hdp : (0 : ℝ) < z.den := Nat.cast_pos.mpr z.den_pos
  refine ⟨by unfold coarseRoot rootScale; positivity, ?_, ?_⟩
  · rw [he, coarseRoot, Rat.cast_div]
    have h : ∀ a b : ℝ, a / b / 4 = (a / 2) / (2 * b) := by
      intro a b
      ring
    rw [h, div_pow]
    exact div_le_div₀ (by positivity) hnum.1 hdp hden.2
  · rw [he, coarseRoot, Rat.cast_div]
    have h : ∀ a b : ℝ, 4 * (a / b) = (2 * a) / (b / 2) := by
      intro a b
      ring
    rw [h, div_pow]
    exact div_le_div₀ (le_trans (by positivity) hnum.2) hnum.2 (by positivity) hden.1

end AmplitudeNorm.Amplification
