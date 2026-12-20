import AmplitudeNorm.FixedAlgebraicApproximation
import PlanarHom.RestrictedIterationMachine
import PlanarHom.ConditionalMachines
import PlanarHom.EncodingSizeBounds

/-! Executable coefficient-list bisection and its genuine TM2 building blocks.
Fixed algebraic certificates are hardwired data; no runtime polynomial object
or unproved real-number computation is used by the executable evaluator. -/
open scoped BigOperators Polynomial
namespace AmplitudeNorm.AlgebraicBisectionMachine
open FixedAlgebraicApproximation

def horner : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: cs, x => c + x * horner cs x

/-- Low-degree coefficient first. This conversion is only used to choose fixed data. -/
noncomputable def coefficients (p : ℚ[X]) : List ℚ :=
  List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i)

theorem horner_ofFn (n : ℕ) (c : Fin n → ℚ) (x : ℚ) :
    horner (List.ofFn c) x = ∑ i, c i * x ^ (i : ℕ) := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
      rw [List.ofFn_succ, horner, ih, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem horner_coefficients (p : ℚ[X]) (x : ℚ) : horner (coefficients p) x = p.eval x := by
  rw [coefficients, horner_ofFn, Polynomial.eval_eq_sum_range]
  exact Fin.sum_univ_eq_sum_range (fun i => p.coeff i * x ^ i) (p.natDegree + 1)

def step (cs : List ℚ) (v : ℚ × ℚ) : ℚ × ℚ :=
  let m := (v.1 + v.2) / 2
  if horner cs m ≤ 0 then (m, v.2) else (v.1, m)

def run (cs : List ℚ) (l u : ℚ) : ℕ → ℚ × ℚ
  | 0 => (l, u)
  | k + 1 => step cs (run cs l u k)

theorem step_coefficients (p : ℚ[X]) (v : ℚ × ℚ) :
    step (coefficients p) v = bisectStep p v := by
  simp only [step, bisectStep, horner_coefficients]

theorem run_coefficients (p : ℚ[X]) (l u : ℚ) (k : ℕ) :
    run (coefficients p) l u k = bisect p l u k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [run, bisect, ih, step_coefficients]

/-- Actual finite hardwired data, obtained from the proved algebraic certificate. -/
structure Data (a : ℝ) where
  coeffs : List ℚ
  lower : ℚ
  upper : ℚ
  correct : ∀ k, |((run coeffs lower upper k).1 : ℝ) - a| ≤
    ((upper - lower : ℚ) : ℝ) / (2 : ℝ) ^ k

/-- No efficient-approximation assumption: this follows from algebraicity. -/
theorem exists_data (a : ℝ) (ha : IsAlgebraic ℚ a) : Nonempty (Data a) := by
  obtain ⟨c⟩ := exists_rootCertificate a ha
  refine ⟨⟨coefficients c.polynomial, c.lower, c.upper, ?_⟩⟩
  intro k
  rw [run_coefficients]
  exact c.bisect_error k

open PlanarHom PlanarHom.Complexity PlanarHom.ArithmeticCircuitPrimitives
open PlanarHom.RationalCircuits PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.BinaryArithmetic

theorem fp_horner (cs : List ℚ) : FP BitEncoding.rat BitEncoding.rat (horner cs) := by
  induction cs with
  | nil => exact fp_const _ _ 0
  | cons c cs ih =>
      exact ((fp_const _ _ c).pair (((fp_id _).pair ih).comp fp_rational_multiplication)).comp
        fp_rational_addition

theorem fp_rat_negative : FP BitEncoding.rat BitEncoding.bool (fun q : ℚ => decide (q < 0)) := by
  have h := (fp_rat_num.comp fp_int_parts).comp (fp_fst BitEncoding.bool BitEncoding.nat)
  apply h.congr
  intro q
  change (intParts q.num).1 = decide (q < 0)
  simp only [← Rat.num_neg]
  cases q.num <;> simp [intParts]

theorem fp_rat_nonpositive : FP BitEncoding.rat BitEncoding.bool (fun q : ℚ => decide (q ≤ 0)) := by
  exact (fp_rational_negation.comp fp_rat_negative |>.comp
    (fp_bool_unary BitEncoding.bool Bool.not)).congr (fun q => by
      by_cases hq : q ≤ 0
      · simp [hq, not_lt.mpr hq]
      · simp [hq, lt_of_not_ge hq])

theorem fp_midpoint : FP (BitEncoding.rat.prod BitEncoding.rat) BitEncoding.rat
    (fun v : ℚ × ℚ => (v.1 + v.2) / 2) := by
  exact (fp_rational_addition.pair (fp_const _ _ 2)).comp fp_rational_division

/-- A real TM2 polynomial-time body: Horner arithmetic, exact sign, and branch. -/
theorem fp_step (cs : List ℚ) :
    FP (BitEncoding.rat.prod BitEncoding.rat) (BitEncoding.rat.prod BitEncoding.rat) (step cs) := by
  have hc := (fp_midpoint.comp (fp_horner cs)).comp fp_rat_nonpositive
  exact hc.ite (fp_midpoint.pair (fp_snd _ _)) ((fp_fst _ _).pair fp_midpoint)

private theorem mkRat_double (z : ℤ) (d : ℕ) (hd : 0 < d) :
    mkRat (2 * z) (2 * d) = mkRat z d := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [Rat.mkRat_eq_div, Int.cast_mul, Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

private theorem mkRat_midpoint (z w : ℤ) (d : ℕ) (hd : 0 < d) :
    (mkRat z d + mkRat w d) / 2 = mkRat (z + w) (2 * d) := by
  simp only [Rat.mkRat_eq_div, Int.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Common dyadic representatives grow only exponentially in the iteration
count, regardless of which comparison branches occur. -/
theorem run_representatives (cs : List ℚ) (z w : ℤ) (D C : ℕ)
    (hD : 0 < D) (hz : z.natAbs ≤ C) (hw : w.natAbs ≤ C) (k : ℕ) :
    ∃ z' w' : ℤ,
      run cs (mkRat z D) (mkRat w D) k =
        (mkRat z' (D * 2 ^ k), mkRat w' (D * 2 ^ k)) ∧
      z'.natAbs ≤ C * 2 ^ k ∧ w'.natAbs ≤ C * 2 ^ k := by
  induction k with
  | zero => exact ⟨z, w, by simp [run], by simpa using hz, by simpa using hw⟩
  | succ k ih =>
      obtain ⟨z', w', he, hz', hw'⟩ := ih
      have hd : 0 < D * 2 ^ k := Nat.mul_pos hD (by positivity)
      have heD : D * 2 ^ (k + 1) = 2 * (D * 2 ^ k) := by ring
      have hsum : (z' + w').natAbs ≤ C * 2 ^ (k + 1) :=
        (Int.natAbs_add_le _ _).trans (by rw [pow_succ]; nlinarith)
      have hz2 : (2 * z').natAbs ≤ C * 2 ^ (k + 1) := by
        simp only [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl, pow_succ]
        nlinarith
      have hw2 : (2 * w').natAbs ≤ C * 2 ^ (k + 1) := by
        simp only [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl, pow_succ]
        nlinarith
      rw [run, he]
      simp only [step]
      split_ifs
      · refine ⟨z' + w', 2 * w', ?_, hsum, hw2⟩
        rw [heD, mkRat_double _ _ hd, mkRat_midpoint _ _ _ hd]
      · refine ⟨2 * z', z' + w', ?_, hz2, hsum⟩
        rw [heD, mkRat_double _ _ hd, mkRat_midpoint _ _ _ hd]

private theorem mul_two_pow_le (C k : ℕ) : C * 2 ^ k ≤ (C + 2) ^ (k + 1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) k)

noncomputable def sizePolynomial (C D : ℕ) : Polynomial ℕ :=
  Polynomial.C 3 * (EncodingSizeBounds.rationalOutputPolynomial (C + 2) (D + 2)).comp
    (Polynomial.X + Polynomial.C 1) + Polynomial.C 1

/-- Bound on the actual canonical binary rational-pair encoding, derived from
dyadic numerator/denominator bounds and the proved normalization machine. -/
theorem run_encoding_length (cs : List ℚ) (z w : ℤ) (D C : ℕ)
    (hD : 0 < D) (hz : z.natAbs ≤ C) (hw : w.natAbs ≤ C) (k : ℕ) :
    ((BitEncoding.rat.prod BitEncoding.rat).encode
      (run cs (mkRat z D) (mkRat w D) k)).length ≤ (sizePolynomial C D).eval k := by
  obtain ⟨z', w', he, hz', hw'⟩ := run_representatives cs z w D C hD hz hw k
  have hden := mul_two_pow_le D k
  have hl := EncodingSizeBounds.rational_encoding_length_le
    (hz'.trans (mul_two_pow_le C k)) hden
  have hr := EncodingSizeBounds.rational_encoding_length_le
    (hw'.trans (mul_two_pow_le C k)) hden
  rw [he, BitEncoding.prod_length]
  simp only [sizePolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
  omega

private theorem exists_representatives (l u : ℚ) :
    ∃ z w : ℤ, ∃ D C : ℕ, 0 < D ∧ l = mkRat z D ∧ u = mkRat w D ∧
      z.natAbs ≤ C ∧ w.natAbs ≤ C := by
  obtain ⟨D, hD, z, hz⟩ := PlanarHom.IntegerCoordinateBounds.exists_common_denominator
    (fun b : Bool => if b then l else u)
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨z true, z false, D, (z true).natAbs + (z false).natAbs, hD, ?_, ?_, by omega, by omega⟩
  · rw [Rat.mkRat_eq_div]
    apply (eq_div_iff hD').mpr
    simpa only [Bool.true_eq, ↓reduceIte, mul_comm] using hz true
  · rw [Rat.mkRat_eq_div]
    apply (eq_div_iff hD').mpr
    simpa only [Bool.false_eq_true, ↓reduceIte, mul_comm] using hz false

theorem run_eq_iterate (cs : List ℚ) (l u : ℚ) (k : ℕ) :
    run cs l u k = (step cs)^[k] (l, u) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [run, ih, Function.iterate_succ_apply']

/-- Genuine unary-precision polynomial-time TM2 bisection, for any fixed finite
coefficient list and fixed rational endpoints. The iterator's intermediate-size
obligation is proved, not assumed. -/
theorem fp_run (cs : List ℚ) (l u : ℚ) :
    FP BitEncoding.unaryNat (BitEncoding.rat.prod BitEncoding.rat) (run cs l u) := by
  obtain ⟨z, w, D, C, hD, hl, hu, hz, hw⟩ := exists_representatives l u
  obtain ⟨body⟩ := fp_step cs
  have machine := BoundedIterationMachine.fromSeedComputer
    (BitEncoding.rat.prod BitEncoding.rat) (step cs) (l, u) body (sizePolynomial C D)
    (by
      intro n i hi
      rw [← run_eq_iterate, hl, hu]
      exact (run_encoding_length cs z w D C hD hz hw i).trans
        (MachineComposition.natPolynomial_monotone _ hi))
  exact (show FP BitEncoding.unaryNat (BitEncoding.rat.prod BitEncoding.rat)
    (fun n => (step cs)^[n] (l, u)) from ⟨machine⟩).congr
      (fun n => (run_eq_iterate cs l u n).symm)

/-- Every fixed real algebraic constant has an actual unary-precision FP
rational approximator, with a fixed initial-width factor in its error bound. -/
theorem exists_fp_approximator (a : ℝ) (ha : IsAlgebraic ℚ a) :
    ∃ f : ℕ → ℚ, FP BitEncoding.unaryNat BitEncoding.rat f ∧
      ∃ W : ℚ, ∀ k, |(f k : ℝ) - a| ≤ (W : ℝ) / (2 : ℝ) ^ k := by
  obtain ⟨d⟩ := exists_data a ha
  refine ⟨fun k => (run d.coeffs d.lower d.upper k).1,
    (fp_run d.coeffs d.lower d.upper).comp (fp_fst _ _), d.upper - d.lower, d.correct⟩

theorem fp_polynomial_bisect_lower (p : ℚ[X]) (l u : ℚ) :
    FP BitEncoding.unaryNat BitEncoding.rat (fun k => (bisect p l u k).1) := by
  exact ((fp_run (coefficients p) l u).comp (fp_fst _ _)).congr
    (fun k => congrArg Prod.fst (run_coefficients p l u k))

/-- Fixed-field real-part approximation is polynomial-time in the actual
coordinate code and unary precision, with the earlier proved semantic error. -/
theorem fp_approximateReal (G : Library) :
    FP (G.fieldEncoding.prod BitEncoding.unaryNat) BitEncoding.rat
      (fun p : G.fixedField × ℕ => approximateReal G p.1 p.2) := by
  apply FiniteRationalCircuits.fp_sum
  intro i
  have hq := (fp_fst G.fieldEncoding BitEncoding.unaryNat).comp
    (FixedFieldArithmetic.fp_coordinate G.fieldBasis i)
  have hr := (fp_snd G.fieldEncoding BitEncoding.unaryNat).comp
    (fp_polynomial_bisect_lower (basisRealCertificate G i).polynomial
      (basisRealCertificate G i).lower (basisRealCertificate G i).upper)
  exact (hq.pair hr).comp fp_rational_multiplication

theorem fp_approximateImag (G : Library) :
    FP (G.fieldEncoding.prod BitEncoding.unaryNat) BitEncoding.rat
      (fun p : G.fixedField × ℕ => approximateImag G p.1 p.2) := by
  apply FiniteRationalCircuits.fp_sum
  intro i
  have hq := (fp_fst G.fieldEncoding BitEncoding.unaryNat).comp
    (FixedFieldArithmetic.fp_coordinate G.fieldBasis i)
  have hr := (fp_snd G.fieldEncoding BitEncoding.unaryNat).comp
    (fp_polynomial_bisect_lower (basisImagCertificate G i).polynomial
      (basisImagCertificate G i).lower (basisImagCertificate G i).upper)
  exact (hq.pair hr).comp fp_rational_multiplication

/-- Output consists of two exact rational codes, not a real-valued oracle. -/
theorem fp_approximatePair (G : Library) :
    FP (G.fieldEncoding.prod BitEncoding.unaryNat) (BitEncoding.rat.prod BitEncoding.rat)
      (fun p : G.fixedField × ℕ => (approximateReal G p.1 p.2, approximateImag G p.1 p.2)) :=
  (fp_approximateReal G).pair (fp_approximateImag G)

end AmplitudeNorm.AlgebraicBisectionMachine
