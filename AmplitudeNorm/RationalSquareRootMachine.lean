import AmplitudeNorm.AlgebraicBisectionMachine

/-! A genuine unary-precision machine for rational square roots in [0,1].
The radicand is a variable rational input, never a root oracle. -/
namespace AmplitudeNorm.RationalSquareRootMachine
open scoped BigOperators Polynomial
open AlgebraicBisectionMachine
open PlanarHom PlanarHom.Complexity PlanarHom.ArithmeticCircuitPrimitives
open PlanarHom.RationalCircuits PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.BinaryArithmetic

abbrev State := ℚ × (ℚ × ℚ)
def encoding : BitEncoding State := BitEncoding.rat.prod (BitEncoding.rat.prod BitEncoding.rat)

def step (s : State) : State :=
  let m := (s.2.1 + s.2.2) / 2
  if m * m ≤ s.1 then (s.1, (m, s.2.2)) else (s.1, (s.2.1, m))

def run (q : ℚ) (k : ℕ) : ℚ × ℚ :=
  AlgebraicBisectionMachine.run [-q, 0, 1] 0 1 k

theorem step_eq (q : ℚ) (v : ℚ × ℚ) :
    step (q, v) = (q, AlgebraicBisectionMachine.step [-q, 0, 1] v) := by
  simp only [step, AlgebraicBisectionMachine.step, horner]
  have h (m : ℚ) : -q + m * (0 + m * (1 + m * 0)) ≤ 0 ↔ m * m ≤ q := by
    constructor <;> intro hh <;> nlinarith
  simp only [h]
  split_ifs <;> rfl

theorem iterate_eq (q : ℚ) (k : ℕ) : step^[k] (q, (0, 1)) = (q, run q k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, step_eq]; rfl

theorem fp_step : FP encoding encoding step := by
  have hq := fp_fst BitEncoding.rat (BitEncoding.rat.prod BitEncoding.rat)
  have hv := fp_snd BitEncoding.rat (BitEncoding.rat.prod BitEncoding.rat)
  have hm := hv.comp fp_midpoint
  have hs := (hm.pair hm).comp fp_rational_multiplication
  have hc := ((hs.pair hq).comp fp_rational_subtraction).comp fp_rat_nonpositive
  have hl := hm.pair (hv.comp (fp_snd _ _))
  have hr := (hv.comp (fp_fst _ _)).pair hm
  exact (hc.ite (hq.pair hl) (hq.pair hr)).congr (fun s => by
    simp only [Function.comp_apply, sub_nonpos, step])

/-- Internal source physically contains the unary counter and the prepared seed. -/
def preparedEncoding : BitEncoding (ℚ × ℕ) :=
  (BitEncoding.unaryNat.prod encoding).retract
    (fun p => (p.2, (p.1, (0, 1)))) (fun v => (v.2.1, v.1)) (by intro p; rfl)

private theorem run_length (q : ℚ) (k : ℕ) :
    ((BitEncoding.rat.prod BitEncoding.rat).encode (run q k)).length ≤
      (sizePolynomial 1 1).eval k := by
  simpa only [Rat.mkRat_eq_div, Int.cast_zero, Int.cast_one, Nat.cast_one, zero_div, div_one, run] using
    run_encoding_length [-q, 0, 1] 0 1 1 1 (by decide) (by decide) (by decide) k

/-- Actual TM2 square-root bisection with a variable rational radicand. -/
theorem fp_run : FP (BitEncoding.rat.prod BitEncoding.unaryNat)
    (BitEncoding.rat.prod BitEncoding.rat) (fun p : ℚ × ℕ => run p.1 p.2) := by
  obtain ⟨body⟩ := fp_step
  let P : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + sizePolynomial 1 1 + Polynomial.C 1
  have loop := BoundedIterationMachine.computerOn preparedEncoding encoding step
    Prod.snd (fun p => (p.1, (0, 1))) (fun _ => rfl) body P (by
      intro p i hi
      rw [iterate_eq]
      simp only [encoding, BitEncoding.prod_length]
      have hv := run_length p.1 i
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
  have hl : FP preparedEncoding encoding (fun p : ℚ × ℕ => step^[p.2] (p.1, (0, 1))) := ⟨loop⟩
  exact ((hp.comp hl).comp (fp_snd _ _)).congr (fun p => by simp [iterate_eq])

theorem run_contains (q : ℚ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    (0 : ℝ) ≤ (run q k).1 ∧ ((run q k).1 : ℝ) ≤ Real.sqrt (q : ℝ) ∧
      Real.sqrt (q : ℝ) ≤ ((run q k).2 : ℝ) ∧ ((run q k).2 : ℝ) ≤ 1 := by
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  have hs := Real.sqrt_nonneg (q : ℝ)
  have hsq := Real.sq_sqrt hq'
  induction k with
  | zero =>
      simp only [run, AlgebraicBisectionMachine.run, Rat.cast_zero, Rat.cast_one]
      exact ⟨le_rfl, hs, by nlinarith, le_rfl⟩
  | succ k ih =>
      have hm : (((run q k).1 + (run q k).2) / 2 : ℚ) ∈ Set.Icc (run q k).1 (run q k).2 := by
        have hlo : (run q k).1 ≤ (run q k).2 := by exact_mod_cast ih.2.1.trans ih.2.2.1
        constructor <;> linarith
      have hm0 : (0 : ℝ) ≤ ((((run q k).1 + (run q k).2) / 2 : ℚ) : ℝ) := by
        push_cast
        linarith [ih.1, ih.2.1, ih.2.2.1]
      have he : run q (k+1) = (step (q, run q k)).2 := by
        rw [step_eq]
        rfl
      rw [he]
      simp only [step]
      split_ifs with h
      · have hc : (((((run q k).1 + (run q k).2) / 2 : ℚ) : ℝ)) ^ 2 ≤ q := by
          rw [pow_two]
          exact_mod_cast h
        refine ⟨hm0, by nlinarith, ih.2.2.1, ih.2.2.2⟩
      · have hc : (q : ℝ) < (((((run q k).1 + (run q k).2) / 2 : ℚ) : ℝ)) ^ 2 := by
          rw [pow_two]
          exact_mod_cast lt_of_not_ge h
        refine ⟨ih.1, ih.2.1, by nlinarith, ?_⟩
        have hu : (((((run q k).1 + (run q k).2) / 2 : ℚ) : ℝ)) ≤ ((run q k).2 : ℝ) := by
          exact_mod_cast hm.2
        exact hu.trans ih.2.2.2

theorem run_width (q : ℚ) (k : ℕ) :
    (run q k).2 - (run q k).1 = 1 / (2 : ℚ) ^ k := by
  change (AlgebraicBisectionMachine.run [-q,0,1] 0 1 k).2 -
    (AlgebraicBisectionMachine.run [-q,0,1] 0 1 k).1 = _
  induction k with
  | zero => simp [AlgebraicBisectionMachine.run]
  | succ k ih =>
      simp only [AlgebraicBisectionMachine.run, AlgebraicBisectionMachine.step]
      split_ifs <;> dsimp only
      all_goals
        calc
          _ = ((AlgebraicBisectionMachine.run [-q,0,1] 0 1 k).2 -
            (AlgebraicBisectionMachine.run [-q,0,1] 0 1 k).1) / 2 := by ring
          _ = _ := by rw [ih, pow_succ]; ring

def approximate (q : ℚ) (k : ℕ) : ℚ := (run q k).1

theorem fp_approximate : FP (BitEncoding.rat.prod BitEncoding.unaryNat) BitEncoding.rat
    (fun p : ℚ × ℕ => approximate p.1 p.2) := fp_run.comp (fp_fst _ _)

theorem approximate_error (q : ℚ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    |(approximate q k : ℝ) - Real.sqrt (q : ℝ)| ≤ 1 / (2 : ℝ) ^ k := by
  have h := run_contains q hq hq1 k
  have hw := congrArg (fun r : ℚ => (r : ℝ)) (run_width q k)
  push_cast at hw
  rw [approximate, abs_of_nonpos (sub_nonpos.mpr h.2.1)]
  linarith [h.2.2.1]

def squared (v : ℚ × ℚ) : ℚ := v.1 * v.1 + v.2 * v.2
def scale (v : ℚ × ℚ) : ℚ := 1 + squared v
def normalized (v : ℚ × ℚ) : ℚ := squared v / (scale v * scale v)
def modulus (v : ℚ × ℚ) (k : ℕ) : ℚ := scale v * approximate (normalized v) k

def complexValue (v : ℚ × ℚ) : ℂ := (v.1 : ℂ) + (v.2 : ℂ) * Complex.I

theorem fp_squared : FP (BitEncoding.rat.prod BitEncoding.rat) BitEncoding.rat squared := by
  have l := fp_fst BitEncoding.rat BitEncoding.rat
  have r := fp_snd BitEncoding.rat BitEncoding.rat
  exact (((l.pair l).comp fp_rational_multiplication).pair
    ((r.pair r).comp fp_rational_multiplication)).comp fp_rational_addition

theorem fp_scale : FP (BitEncoding.rat.prod BitEncoding.rat) BitEncoding.rat scale :=
  ((fp_const _ _ 1).pair fp_squared).comp fp_rational_addition

theorem fp_normalized : FP (BitEncoding.rat.prod BitEncoding.rat) BitEncoding.rat normalized :=
  (fp_squared.pair ((fp_scale.pair fp_scale).comp fp_rational_multiplication)).comp fp_rational_division

theorem fp_modulus : FP ((BitEncoding.rat.prod BitEncoding.rat).prod BitEncoding.unaryNat)
    BitEncoding.rat (fun p : (ℚ × ℚ) × ℕ => modulus p.1 p.2) := by
  have hv := fp_fst (BitEncoding.rat.prod BitEncoding.rat) BitEncoding.unaryNat
  have hk := fp_snd (BitEncoding.rat.prod BitEncoding.rat) BitEncoding.unaryNat
  exact ((hv.comp fp_scale).pair (((hv.comp fp_normalized).pair hk).comp fp_approximate)).comp
    fp_rational_multiplication

theorem scale_pos (v : ℚ × ℚ) : 0 < scale v := by
  unfold scale squared
  nlinarith [sq_nonneg v.1, sq_nonneg v.2]

theorem normalized_bounds (v : ℚ × ℚ) : 0 ≤ normalized v ∧ normalized v ≤ 1 := by
  have ht : 0 ≤ squared v := by unfold squared; nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have hs := scale_pos v
  constructor
  · exact div_nonneg ht (mul_nonneg hs.le hs.le)
  · apply (div_le_one (mul_pos hs hs)).mpr
    unfold scale
    nlinarith [sq_nonneg (squared v)]

/-- Rational rescaling reduces every complex pair to normalized square root. -/
theorem scaled_sqrt (v : ℚ × ℚ) :
    (scale v : ℝ) * Real.sqrt (normalized v : ℝ) = ‖complexValue v‖ := by
  have hs : (0 : ℝ) < scale v := by exact_mod_cast scale_pos v
  have ht : (0 : ℝ) ≤ normalized v := by exact_mod_cast (normalized_bounds v).1
  have hroot := Real.sq_sqrt ht
  have hsqrt := Real.sqrt_nonneg (normalized v : ℝ)
  have hrel : (normalized v : ℝ) * ((scale v : ℝ) * (scale v : ℝ)) = squared v := by
    simp only [normalized, Rat.cast_div, Rat.cast_mul]
    exact div_mul_cancel₀ _ (mul_ne_zero hs.ne' hs.ne')
  have hn : ‖complexValue v‖ ^ 2 = (squared v : ℝ) := by
    rw [Complex.sq_norm]
    simp [complexValue, squared, Complex.normSq_apply]
  have hh : ((scale v : ℝ) * Real.sqrt (normalized v : ℝ)) ^ 2 = ‖complexValue v‖ ^ 2 := by
    rw [mul_pow, hroot, hn]
    nlinarith [hrel]
  nlinarith [norm_nonneg (complexValue v), mul_nonneg hs.le hsqrt]

/-- Actual canonical rational output approximates the modulus of an arbitrary
rational complex pair, with explicit scale factor and unary precision. -/
theorem modulus_error (v : ℚ × ℚ) (k : ℕ) :
    |(modulus v k : ℝ) - ‖complexValue v‖| ≤ (scale v : ℝ) / (2 : ℝ) ^ k := by
  rw [← scaled_sqrt, modulus, Rat.cast_mul, ← mul_sub, abs_mul,
    abs_of_pos (by exact_mod_cast scale_pos v : (0 : ℝ) < scale v)]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left
    (approximate_error (normalized v) (normalized_bounds v).1 (normalized_bounds v).2 k)
    (by exact_mod_cast (scale_pos v).le : (0 : ℝ) ≤ scale v)

theorem modulus_nonneg (v : ℚ × ℚ) (k : ℕ) : 0 ≤ modulus v k := by
  apply mul_nonneg (scale_pos v).le
  have h := (run_contains (normalized v) (normalized_bounds v).1 (normalized_bounds v).2 k).1
  exact_mod_cast h

end AmplitudeNorm.RationalSquareRootMachine
