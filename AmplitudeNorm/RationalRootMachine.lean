import AmplitudeNorm.RationalSquareRootMachine
import PlanarHom.UnaryPolynomialMachines
import PlanarHom.BinarySubtractionBits
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Fixed-degree rational root approximation by exact rational bisection.
The exponent is fixed machine data; the radicand and unary precision are inputs.
All running-time claims refer to canonical bit encodings and actual TM2 machines. -/
namespace AmplitudeNorm.RationalRootMachine
open scoped BigOperators Polynomial
open AlgebraicBisectionMachine
open PlanarHom PlanarHom.Complexity PlanarHom.ArithmeticCircuitPrimitives
open PlanarHom.RationalCircuits PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.BinaryArithmetic

/-- Coefficients of a monomial, in increasing degree order. -/
def monomial : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => 0 :: monomial n

theorem horner_monomial (n : ℕ) (x : ℚ) : horner (monomial n) x = x ^ n := by
  induction n with
  | zero => simp [monomial, horner]
  | succ n ih => simp [monomial, horner, ih, pow_succ, mul_comm]

abbrev State := ℚ × (ℚ × ℚ)
def encoding : BitEncoding State := BitEncoding.rat.prod (BitEncoding.rat.prod BitEncoding.rat)

def step (n : ℕ) (s : State) : State :=
  let m := (s.2.1 + s.2.2) / 2
  if m ^ (n+1) ≤ s.1 then (s.1, (m, s.2.2)) else (s.1, (s.2.1, m))

def run (n : ℕ) (q : ℚ) (k : ℕ) : ℚ × ℚ :=
  AlgebraicBisectionMachine.run (-q :: monomial n) 0 1 k

theorem step_eq (n : ℕ) (q : ℚ) (v : ℚ × ℚ) :
    step n (q, v) = (q, AlgebraicBisectionMachine.step (-q :: monomial n) v) := by
  simp only [step, AlgebraicBisectionMachine.step, horner, horner_monomial]
  have h (m : ℚ) : -q + m * m ^ n ≤ 0 ↔ m ^ (n+1) ≤ q := by
    rw [pow_succ']; constructor <;> intro hh <;> linarith
  simp only [h]
  split_ifs <;> rfl

theorem iterate_eq (n : ℕ) (q : ℚ) (k : ℕ) : (step n)^[k] (q, (0, 1)) = (q, run n q k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, step_eq]; rfl

theorem fp_power (n : ℕ) : FP BitEncoding.rat BitEncoding.rat (fun q : ℚ => q ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (fp_const BitEncoding.rat BitEncoding.rat (1 : ℚ))
  | succ n ih =>
      exact ((ih.pair (fp_id _)).comp fp_rational_multiplication).congr
        (fun q => (pow_succ q n).symm)

theorem fp_step (n : ℕ) : FP encoding encoding (step n) := by
  have hq := fp_fst BitEncoding.rat (BitEncoding.rat.prod BitEncoding.rat)
  have hv := fp_snd BitEncoding.rat (BitEncoding.rat.prod BitEncoding.rat)
  have hm := hv.comp fp_midpoint
  have hs := hm.comp (fp_power (n+1))
  have hc := ((hs.pair hq).comp fp_rational_subtraction).comp fp_rat_nonpositive
  have hl := hm.pair (hv.comp (fp_snd _ _))
  have hr := (hv.comp (fp_fst _ _)).pair hm
  exact (hc.ite (hq.pair hl) (hq.pair hr)).congr (fun s => by
    simp only [Function.comp_apply, sub_nonpos, step])

def preparedEncoding : BitEncoding (ℚ × ℕ) :=
  (BitEncoding.unaryNat.prod encoding).retract
    (fun p => (p.2, (p.1, (0, 1)))) (fun v => (v.2.1, v.1)) (by intro p; rfl)

private theorem run_length (n : ℕ) (q : ℚ) (k : ℕ) :
    ((BitEncoding.rat.prod BitEncoding.rat).encode (run n q k)).length ≤
      (sizePolynomial 1 1).eval k := by
  simpa only [Rat.mkRat_eq_div, Int.cast_zero, Int.cast_one, Nat.cast_one, zero_div, div_one, run] using
    run_encoding_length (-q :: monomial n) 0 1 1 1 (by decide) (by decide) (by decide) k

/-- A genuine TM2 computation, with every intermediate encoding polynomially bounded. -/
theorem fp_run (n : ℕ) : FP (BitEncoding.rat.prod BitEncoding.unaryNat)
    (BitEncoding.rat.prod BitEncoding.rat) (fun p : ℚ × ℕ => run n p.1 p.2) := by
  obtain ⟨body⟩ := fp_step n
  let P : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + sizePolynomial 1 1 + Polynomial.C 1
  have loop := BoundedIterationMachine.computerOn preparedEncoding encoding (step n)
    Prod.snd (fun p => (p.1, (0, 1))) (fun _ => rfl) body P (by
      intro p i hi
      rw [iterate_eq]
      simp only [encoding, BitEncoding.prod_length]
      have hv := run_length n p.1 i
      simp only [BitEncoding.prod_length] at hv
      have hn : p.2 ≤ (preparedEncoding.encode p).length := by
        simp only [preparedEncoding, BitEncoding.retract, BitEncoding.prod_length,
          BitEncoding.unaryNat_length]
        omega
      have hq : (BitEncoding.rat.encode p.1).length ≤ (preparedEncoding.encode p).length := by
        simp only [preparedEncoding, BitEncoding.retract, encoding, BitEncoding.prod_length,
          BitEncoding.unaryNat_length]
        omega
      have hm := MachineComposition.natPolynomial_monotone (sizePolynomial 1 1) (hi.trans hn)
      dsimp only at hm
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have prep := (fp_snd BitEncoding.rat BitEncoding.unaryNat).pair
    ((fp_fst BitEncoding.rat BitEncoding.unaryNat).pair
      (fp_const (BitEncoding.rat.prod BitEncoding.unaryNat)
        (BitEncoding.rat.prod BitEncoding.rat) (0, 1)))
  have hp : FP (BitEncoding.rat.prod BitEncoding.unaryNat) preparedEncoding id :=
    prep.transportOutput (fun _ => rfl)
  have hl : FP preparedEncoding encoding (fun p : ℚ × ℕ => (step n)^[p.2] (p.1, (0, 1))) := ⟨loop⟩
  exact ((hp.comp hl).comp (fp_snd _ _)).congr (fun p => by simp [iterate_eq])

/-- Bisection encloses any nonnegative root in the unit interval. -/
theorem run_contains (n : ℕ) (q : ℚ) (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (he : x ^ (n+1) = q) (k : ℕ) :
    (0 : ℝ) ≤ (run n q k).1 ∧ ((run n q k).1 : ℝ) ≤ x ∧
      x ≤ ((run n q k).2 : ℝ) ∧ ((run n q k).2 : ℝ) ≤ 1 := by
  induction k with
  | zero =>
      simp only [run, AlgebraicBisectionMachine.run, Rat.cast_zero, Rat.cast_one]
      exact ⟨le_rfl, hx, hx1, le_rfl⟩
  | succ k ih =>
      let m : ℚ := ((run n q k).1 + (run n q k).2) / 2
      have hm0 : (0 : ℝ) ≤ m := by dsimp [m]; push_cast; linarith
      have hm1 : (m : ℝ) ≤ (run n q k).2 := by dsimp [m]; push_cast; linarith
      have hm2 : ((run n q k).1 : ℝ) ≤ m := by dsimp [m]; push_cast; linarith
      have hr : run n q (k+1) = (step n (q, run n q k)).2 := by rw [step_eq]; rfl
      rw [hr]
      simp only [step]
      split_ifs with h
      · have hc : (m : ℝ) ^ (n+1) ≤ x ^ (n+1) := by rw [he]; exact_mod_cast h
        have hmx : (m : ℝ) ≤ x := (pow_le_pow_iff_left₀ hm0 hx (by omega)).mp hc
        exact ⟨hm0, hmx, ih.2.2.1, ih.2.2.2⟩
      · have hc : x ^ (n+1) < (m : ℝ) ^ (n+1) := by rw [he]; exact_mod_cast lt_of_not_ge h
        have hxm : x ≤ (m : ℝ) := le_of_lt ((pow_lt_pow_iff_left₀ hx hm0 (by omega)).mp hc)
        exact ⟨ih.1, ih.2.1, hxm, hm1.trans ih.2.2.2⟩

theorem run_width (n : ℕ) (q : ℚ) (k : ℕ) :
    (run n q k).2 - (run n q k).1 = 1 / (2 : ℚ) ^ k := by
  change (AlgebraicBisectionMachine.run (-q :: monomial n) 0 1 k).2 -
    (AlgebraicBisectionMachine.run (-q :: monomial n) 0 1 k).1 = _
  induction k with
  | zero => simp [AlgebraicBisectionMachine.run]
  | succ k ih =>
      simp only [AlgebraicBisectionMachine.run, AlgebraicBisectionMachine.step]
      split_ifs <;> dsimp only
      all_goals
        calc
          _ = ((AlgebraicBisectionMachine.run (-q :: monomial n) 0 1 k).2 -
            (AlgebraicBisectionMachine.run (-q :: monomial n) 0 1 k).1) / 2 := by ring
          _ = _ := by rw [ih, pow_succ]; ring

def lower (n : ℕ) (q : ℚ) (k : ℕ) : ℚ := (run n q k).1

theorem fp_lower (n : ℕ) : FP (BitEncoding.rat.prod BitEncoding.unaryNat) BitEncoding.rat
    (fun p : ℚ × ℕ => lower n p.1 p.2) := (fp_run n).comp (fp_fst _ _)

theorem lower_error (n : ℕ) (q : ℚ) (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (he : x ^ (n+1) = q) (k : ℕ) :
    |(lower n q k : ℝ) - x| ≤ 1 / (2 : ℝ) ^ k := by
  have h := run_contains n q x hx hx1 he k
  have hw := congrArg (fun r : ℚ => (r : ℝ)) (run_width n q k)
  push_cast at hw
  rw [lower, abs_of_nonpos (sub_nonpos.mpr h.2.1)]
  linarith [h.2.2.1]


/-- Upper endpoints ensure strict positivity whenever the true root is positive. -/
def upper (n : ℕ) (q : ℚ) (k : ℕ) : ℚ := (run n q k).2

theorem fp_upper (n : ℕ) : FP (BitEncoding.rat.prod BitEncoding.unaryNat) BitEncoding.rat
    (fun p : ℚ × ℕ => upper n p.1 p.2) := (fp_run n).comp (fp_snd _ _)

theorem upper_error (n : ℕ) (q : ℚ) (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (he : x ^ (n+1) = q) (k : ℕ) :
    |(upper n q k : ℝ) - x| ≤ 1 / (2 : ℝ) ^ k := by
  have h := run_contains n q x hx hx1 he k
  have hw := congrArg (fun r : ℚ => (r : ℝ)) (run_width n q k)
  push_cast at hw
  rw [upper, abs_of_nonneg (sub_nonneg.mpr h.2.2.1)]
  linarith [h.2.1]

def scale (q : ℚ) : ℚ := 1 + q
def normalized (n : ℕ) (q : ℚ) : ℚ := q / (scale q) ^ (n+1)
def raw (n : ℕ) (q : ℚ) (k : ℕ) : ℚ := scale q * upper n (normalized n q) k

theorem fp_scale : FP BitEncoding.rat BitEncoding.rat scale :=
  ((fp_const _ _ 1).pair (fp_id _)).comp fp_rational_addition

theorem fp_normalized (n : ℕ) : FP BitEncoding.rat BitEncoding.rat (normalized n) :=
  ((fp_id _).pair (fp_scale.comp (fp_power (n+1)))).comp fp_rational_division

theorem fp_raw (n : ℕ) : FP (BitEncoding.rat.prod BitEncoding.unaryNat) BitEncoding.rat
    (fun p : ℚ × ℕ => raw n p.1 p.2) := by
  have hq := fp_fst BitEncoding.rat BitEncoding.unaryNat
  have hk := fp_snd BitEncoding.rat BitEncoding.unaryNat
  exact ((hq.comp fp_scale).pair (((hq.comp (fp_normalized n)).pair hk).comp (fp_upper n))).comp
    fp_rational_multiplication

theorem root_bounds (n : ℕ) (q : ℚ) (hq : 0 ≤ q) (x : ℝ) (hx : 0 ≤ x)
    (he : x ^ (n+1) = q) : min (q : ℝ) 1 ≤ x ∧ x ≤ (scale q : ℝ) := by
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  constructor
  · by_cases hx1 : x ≤ 1
    · have hp : x ^ (n+1) ≤ x := by
        rw [pow_succ]
        nlinarith [pow_le_one₀ hx hx1 (n := n)]
      exact (min_le_left _ _).trans (he ▸ hp)
    · exact (min_le_right _ _).trans (le_of_lt (lt_of_not_ge hx1))
  · simp only [scale, Rat.cast_add, Rat.cast_one]
    by_cases hx1 : x ≤ 1
    · linarith
    · have hp := le_self_pow₀ (le_of_lt (lt_of_not_ge hx1)) (show n+1 ≠ 0 by omega)
      rw [he] at hp
      linarith

theorem normalized_root (n : ℕ) (q : ℚ) (hq : 0 ≤ q) (x : ℝ) (hx : 0 ≤ x)
    (he : x ^ (n+1) = q) :
    0 ≤ x / (scale q : ℝ) ∧ x / (scale q : ℝ) ≤ 1 ∧
      (x / (scale q : ℝ)) ^ (n+1) = (normalized n q : ℝ) := by
  have hs : (0 : ℝ) < scale q := by
    have : (0 : ℝ) ≤ q := by exact_mod_cast hq
    simp only [scale, Rat.cast_add, Rat.cast_one]; linarith
  refine ⟨div_nonneg hx hs.le, (div_le_one hs).mpr (root_bounds n q hq x hx he).2, ?_⟩
  simp only [div_pow, he, normalized, Rat.cast_div, Rat.cast_pow]

theorem raw_error (n : ℕ) (q : ℚ) (hq : 0 ≤ q) (x : ℝ) (hx : 0 ≤ x)
    (he : x ^ (n+1) = q) (k : ℕ) :
    |(raw n q k : ℝ) - x| ≤ (scale q : ℝ) / (2 : ℝ) ^ k := by
  have h := normalized_root n q hq x hx he
  have hs : (0 : ℝ) < scale q := by
    have : (0 : ℝ) ≤ q := by exact_mod_cast hq
    simp only [scale, Rat.cast_add, Rat.cast_one]; linarith
  have herr := upper_error n (normalized n q) (x / (scale q : ℝ)) h.1 h.2.1 h.2.2 k
  calc
    _ = |(scale q : ℝ) * ((upper n (normalized n q) k : ℝ) - x / (scale q : ℝ))| := by
      congr 1
      simp only [raw, Rat.cast_mul]
      field_simp
    _ = (scale q : ℝ) * |(upper n (normalized n q) k : ℝ) - x / (scale q : ℝ)| := by
      rw [abs_mul, abs_of_pos hs]
    _ ≤ _ := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left herr hs.le

theorem root_le_raw (n : ℕ) (q : ℚ) (hq : 0 ≤ q) (x : ℝ) (hx : 0 ≤ x)
    (he : x ^ (n+1) = q) (k : ℕ) : x ≤ (raw n q k : ℝ) := by
  have h := normalized_root n q hq x hx he
  have hs : (0 : ℝ) < scale q := by
    have : (0 : ℝ) ≤ q := by exact_mod_cast hq
    simp only [scale, Rat.cast_add, Rat.cast_one]; linarith
  have hh := (run_contains n (normalized n q) (x / (scale q : ℝ)) h.1 h.2.1 h.2.2 k).2.2.1
  exact (div_le_iff₀ hs).mp hh |>.trans_eq (by simp only [raw, upper, Rat.cast_mul]; ring)

/-- Bounds on numerator and denominator from the literal canonical code. -/
theorem rat_code_bounds (q : ℚ) :
    q.num.natAbs ≤ 2 ^ (BitEncoding.rat.encode q).length ∧
    q.den ≤ 2 ^ (BitEncoding.rat.encode q).length := by
  have hn (a : ℕ) : a < 2 ^ (BitEncoding.nat.encode a).length := by
    simpa only [BitEncoding.nat, bitValue_encodeNat] using
      bitValue_lt_pow_length (Computability.encodeNat a)
  have hi (z : ℤ) : z.natAbs ≤ 2 ^ (BitEncoding.int.encode z).length := by
    cases z with
    | ofNat a =>
      have h := hn a
      simp only [BitEncoding.int, BitEncoding.retract, BitEncoding.prod_length,
        BitEncoding.bool, List.length_cons, List.length_nil]
      exact h.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    | negSucc a =>
      have h := hn a
      simp only [BitEncoding.int, BitEncoding.retract, BitEncoding.prod_length,
        BitEncoding.bool, List.length_cons, List.length_nil, Int.natAbs_negSucc]
      exact (show a+1 ≤ 2 ^ (BitEncoding.nat.encode a).length by omega).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
  have hnum := hi q.num
  have hden := (hn q.den).le
  have hl : (BitEncoding.rat.encode q).length =
      2 * (BitEncoding.int.encode q.num).length + (BitEncoding.nat.encode q.den).length + 1 :=
    BitEncoding.prod_length _ _ _
  exact ⟨hnum.trans (Nat.pow_le_pow_right (by omega) (by omega)),
    hden.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

/-- Linear unary accuracy is computed, never supplied as an external size oracle. -/
def precision (q : ℚ) (s : ℕ) : ℕ := 2 * ((BitEncoding.rat.encode q).length + 1) + s

theorem fp_precision : FP (BitEncoding.rat.prod BitEncoding.unaryNat) BitEncoding.unaryNat
    (fun p : ℚ × ℕ => precision p.1 p.2) := by
  have hlen : FP (BitEncoding.rat.prod BitEncoding.unaryNat) BitEncoding.unaryNat
      (fun p : ℚ × ℕ => (BitEncoding.rat.encode p.1).length) :=
    (fp_fst _ _).comp ⟨InputLengthMachine.computer BitEncoding.rat⟩
  have hbase := hlen.comp (UnaryPolynomialMachines.fp_eval
    (Polynomial.C 2 * (Polynomial.X + Polynomial.C 1)))
  exact ((hbase.pair (fp_snd _ _)).comp UnaryPolynomialMachines.fp_add).congr
    (fun p => by simp [precision])

def approximate (n : ℕ) (q : ℚ) (s : ℕ) : ℚ :=
  if q ≤ 0 then 0 else raw n q (precision q s)

theorem fp_approximate (n : ℕ) : FP (BitEncoding.rat.prod BitEncoding.unaryNat) BitEncoding.rat
    (fun p : ℚ × ℕ => approximate n p.1 p.2) := by
  have hq := fp_fst BitEncoding.rat BitEncoding.unaryNat
  have hp := hq.comp fp_rat_nonpositive
  exact hp.ite (fp_const _ _ 0) ((hq.pair fp_precision).comp (fp_raw n))



theorem rational_magnitude_bounds (q : ℚ) (hq : 0 < q) :
    1 / (2 : ℝ) ^ (BitEncoding.rat.encode q).length ≤ (q : ℝ) ∧
    (q : ℝ) ≤ (2 : ℝ) ^ (BitEncoding.rat.encode q).length := by
  have hn : (1 : ℝ) ≤ q.num := by
    have : 0 < q.num := Rat.num_pos.mpr hq
    exact_mod_cast this
  have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hb := rat_code_bounds q
  have hden : (q.den : ℝ) ≤ (2 : ℝ) ^ (BitEncoding.rat.encode q).length := by exact_mod_cast hb.2
  have hnum : (q.num : ℝ) ≤ (2 : ℝ) ^ (BitEncoding.rat.encode q).length := by
    have hh : (q.num : ℝ) ≤ (q.num.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      exact le_abs_self _
    exact hh.trans (by exact_mod_cast hb.1)
  rw [Rat.cast_def]
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by linarith : (0 : ℝ) < q.den)).mpr
    nlinarith [show (0 : ℝ) < 2 ^ (BitEncoding.rat.encode q).length by positivity]
  · exact (div_le_self (by linarith) hd).trans hnum

/-- A uniform relative precision bound, independent of the fixed root degree. -/
theorem scale_le_root_times_pow (n : ℕ) (q : ℚ) (hq : 0 < q) (x : ℝ) (hx : 0 ≤ x)
    (he : x ^ (n+1) = q) :
    (scale q : ℝ) ≤ (2 : ℝ) ^ (2 * ((BitEncoding.rat.encode q).length + 1)) * x := by
  let L := (BitEncoding.rat.encode q).length
  have hB : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  have hb := rational_magnitude_bounds q hq
  have hroot := (root_bounds n q hq.le x hx he).1
  have hlow : 1 / (2 : ℝ) ^ L ≤ x := by
    apply le_trans (le_min hb.1 ?_) hroot
    exact (div_le_one (by positivity)).mpr hB
  have hprod : 1 ≤ (2 : ℝ) ^ L * x := by
    have h := (div_le_iff₀ (show (0 : ℝ) < 2 ^ L by positivity)).mp hlow
    nlinarith
  have hs : (scale q : ℝ) ≤ 2 * (2 : ℝ) ^ L := by
    simp only [scale, Rat.cast_add, Rat.cast_one]
    dsimp [L] at hB ⊢
    linarith [hb.2]
  have hpow : (2 : ℝ) ^ (2 * (L+1)) = 4 * (2 ^ L) ^ 2 := by
    rw [mul_comm 2, pow_mul, pow_succ]; ring
  change (scale q : ℝ) ≤ 2 ^ (2 * (L+1)) * x
  rw [hpow]
  have hm := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 2 * 2 ^ L by positivity)
  nlinarith [show (0 : ℝ) ≤ (2 ^ L) ^ 2 * x by positivity]

/-- Correctness for any supplied real root; the machine itself uses rational arithmetic only. -/
theorem approximate_error (n : ℕ) (q : ℚ) (hq : 0 ≤ q) (x : ℝ) (hx : 0 ≤ x)
    (he : x ^ (n+1) = q) (s : ℕ) :
    |(approximate n q s : ℝ) - x| ≤ x / (2 : ℝ) ^ s := by
  by_cases hq0 : q ≤ 0
  · have heq : q = 0 := le_antisymm hq0 hq
    have hx0 : x = 0 := by
      have hz : x ^ (n+1) = 0 := by simpa only [heq, Rat.cast_zero] using he
      exact (pow_eq_zero_iff (by omega)).mp hz
    simp [approximate, hq0, hx0]
  · rw [approximate, ite_eq_right hq0]
    have hp := scale_le_root_times_pow n q (lt_of_not_ge hq0) x hx he
    calc
      _ ≤ (scale q : ℝ) / (2 : ℝ) ^ (precision q s) := raw_error n q hq x hx he _
      _ ≤ ((2 : ℝ) ^ (2 * ((BitEncoding.rat.encode q).length + 1)) * x) /
          (2 : ℝ) ^ (precision q s) := div_le_div_of_nonneg_right hp (by positivity)
      _ = _ := by rw [precision, pow_add]; field_simp

theorem exists_nonnegative_root (n : ℕ) (q : ℚ) (hq : 0 ≤ q) :
    ∃ x : ℝ, 0 ≤ x ∧ x ^ (n+1) = q := by
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  exact ⟨(q : ℝ) ^ ((n+1 : ℕ) : ℝ)⁻¹, Real.rpow_nonneg hq' _,
    Real.rpow_inv_natCast_pow hq' (by omega)⟩

theorem approximate_nonnegative (n : ℕ) (q : ℚ) (s : ℕ) : 0 ≤ approximate n q s := by
  by_cases hq : q ≤ 0
  · simp [approximate, hq]
  · obtain ⟨x, hx, he⟩ := exists_nonnegative_root n q (lt_of_not_ge hq).le
    have h := hx.trans (root_le_raw n q (lt_of_not_ge hq).le x hx he (precision q s))
    rw [approximate, ite_eq_right hq]
    exact_mod_cast h

@[simp] theorem approximate_zero (n s : ℕ) : approximate n 0 s = 0 := by simp [approximate]

theorem approximate_eq_zero_iff (n : ℕ) (q : ℚ) (hq : 0 ≤ q) (s : ℕ) :
    approximate n q s = 0 ↔ q = 0 := by
  constructor
  · intro hz
    by_contra hq0
    have hp : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    obtain ⟨x, hx, he⟩ := exists_nonnegative_root n q hq
    have hx0 : 0 < x := lt_of_le_of_ne hx (by
      intro h; have : (q : ℝ) = 0 := by rw [← he, ← h]; simp
      exact hq0 (by exact_mod_cast this))
    have h := root_le_raw n q hq x hx he (precision q s)
    have hz' : raw n q (precision q s) = 0 := by simpa [approximate, not_le.mpr hp] using hz
    rw [hz', Rat.cast_zero] at h
    linarith
  · rintro rfl; exact approximate_zero n s

/-- Every fixed positive integer exponent admits a true binary/unary FP root
approximator, nonnegative everywhere and zero exactly at zero on its domain. -/
theorem fixed_root_bit_model (t : ℕ) (ht : 1 ≤ t) :
    ∃ f : ℚ → ℕ → ℚ,
      FP (BitEncoding.rat.prod BitEncoding.unaryNat) BitEncoding.rat
        (fun p : ℚ × ℕ => f p.1 p.2) ∧
      (∀ q s, 0 ≤ f q s) ∧
      (∀ q s, 0 ≤ q → (f q s = 0 ↔ q = 0)) ∧
      (∀ (q : ℚ) (s : ℕ) (x : ℝ), 0 ≤ q → 0 ≤ x → x ^ t = (q : ℝ) →
        |(f q s : ℝ) - x| ≤ x / (2 : ℝ) ^ s) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  exact ⟨approximate n, fp_approximate n, approximate_nonnegative n,
    fun q s hq => approximate_eq_zero_iff n q hq s,
    fun q s x hq hx he => approximate_error n q hq x hx he s⟩



/-- Direct exponent-indexed executable interface (positive degrees intended). -/
def root (t : ℕ) (q : ℚ) (s : ℕ) : ℚ := approximate (t-1) q s

theorem fp_root (t : ℕ) : FP (BitEncoding.rat.prod BitEncoding.unaryNat) BitEncoding.rat
    (fun p : ℚ × ℕ => root t p.1 p.2) := fp_approximate (t-1)

theorem root_nonnegative (t : ℕ) (q : ℚ) (s : ℕ) : 0 ≤ root t q s :=
  approximate_nonnegative (t-1) q s

theorem root_eq_zero_iff (t : ℕ) (q : ℚ) (hq : 0 ≤ q) (s : ℕ) :
    root t q s = 0 ↔ q = 0 := approximate_eq_zero_iff (t-1) q hq s

theorem root_relative_error (t : ℕ) (ht : 1 ≤ t) (q : ℚ) (hq : 0 ≤ q)
    (x : ℝ) (hx : 0 ≤ x) (he : x ^ t = q) (s : ℕ) :
    |(root t q s : ℝ) - x| ≤ x / (2 : ℝ) ^ s := by
  apply approximate_error (t-1) q hq x hx
  simpa only [Nat.sub_add_cancel ht] using he

/-- One-sided bounds are convenient when removing a tensor-power amplification. -/
theorem root_bounds_relative (t : ℕ) (ht : 1 ≤ t) (q : ℚ) (hq : 0 ≤ q)
    (x : ℝ) (hx : 0 ≤ x) (he : x ^ t = q) (s : ℕ) :
    x ≤ (root t q s : ℝ) ∧ (root t q s : ℝ) ≤ (1 + 1 / (2 : ℝ) ^ s) * x := by
  have herr := root_relative_error t ht q hq x hx he s
  constructor
  · by_cases hq0 : q ≤ 0
    · have hqz : q = 0 := le_antisymm hq0 hq
      have hxz : x = 0 := by
        have hh : x ^ t = 0 := by simpa only [hqz, Rat.cast_zero] using he
        exact (pow_eq_zero_iff (by omega)).mp hh
      simp [root, approximate, hq0, hxz]
    · have he' : x ^ (t-1+1) = q := by simpa only [Nat.sub_add_cancel ht] using he
      simpa only [root, approximate, ite_eq_right hq0] using
        root_le_raw (t-1) q hq x hx he' (precision q s)
  · have hh := (abs_le.mp herr).2
    nlinarith [show (1 + 1 / (2 : ℝ) ^ s) * x = x + x / (2 : ℝ) ^ s by ring]

end AmplitudeNorm.RationalRootMachine
