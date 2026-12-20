import AmplitudeNorm.FixedFieldCoordinates
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Rational bisection for fixed real algebraic constants. Existence of the
hardcoded polynomial and interval is mathematical, not a uniform input algorithm.
No polynomial-time machine claim is made in this module. -/
noncomputable section
open scoped Polynomial
namespace AmplitudeNorm
namespace FixedAlgebraicApproximation

def realPoly (p : ℚ[X]) : ℝ[X] := p.map (algebraMap ℚ ℝ)

structure RootCertificate (a : ℝ) where
  polynomial : ℚ[X]
  lower : ℚ
  upper : ℚ
  lower_lt : (lower : ℝ) < a
  lt_upper : a < (upper : ℝ)
  root : (realPoly polynomial).eval a = 0
  monotone : StrictMonoOn (fun x => (realPoly polynomial).eval x)
    (Set.Icc (lower : ℝ) (upper : ℝ))

private theorem positive_derivative_interval (p : ℝ[X]) (a : ℝ)
    (hp : 0 < p.derivative.eval a) :
    ∃ l u : ℚ, (l : ℝ) < a ∧ a < (u : ℝ) ∧
      StrictMonoOn (fun x => p.eval x) (Set.Icc (l : ℝ) (u : ℝ)) := by
  have he : ∀ᶠ x in nhds a, 0 < p.derivative.eval x :=
    p.derivative.continuous.continuousAt.eventually (eventually_gt_nhds hp)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨l, hl, hla⟩ := exists_rat_btwn (show a - ε < a by linarith)
  obtain ⟨u, hau, hu⟩ := exists_rat_btwn (show a < a + ε by linarith)
  refine ⟨l, u, hla, hau, strictMonoOn_of_deriv_pos (convex_Icc _ _) p.continuous.continuousOn ?_⟩
  intro x hx
  have hx' : x ∈ Set.Icc (l : ℝ) (u : ℝ) := interior_subset hx
  rw [p.deriv]
  apply he
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hx'.1, hx'.2]

/-- Every real algebraic number has a rational polynomial and rational interval
on which the polynomial is strictly increasing through that root. -/
theorem exists_rootCertificate (a : ℝ) (ha : IsAlgebraic ℚ a) :
    Nonempty (RootCertificate a) := by
  let p := minpoly ℚ a
  have hr : (realPoly p).eval a = 0 := by
    simpa [realPoly, Polynomial.eval_map, Polynomial.aeval_def] using minpoly.aeval ℚ a
  have hd : (realPoly p).derivative.eval a ≠ 0 := by
    have h := (minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ a)
    simpa [realPoly, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.aeval_def, p] using h
  rcases lt_or_gt_of_ne hd with hn | hp
  · have hpos : 0 < (realPoly (-p)).derivative.eval a := by
      simpa [realPoly] using neg_pos.mpr hn
    obtain ⟨l, u, hl, hu, hm⟩ := positive_derivative_interval (realPoly (-p)) a hpos
    refine ⟨⟨-p, l, u, hl, hu, ?_, hm⟩⟩
    simpa [realPoly] using congrArg Neg.neg hr
  · obtain ⟨l, u, hl, hu, hm⟩ := positive_derivative_interval (realPoly p) a hp
    exact ⟨⟨p, l, u, hl, hu, hr, hm⟩⟩

theorem RootCertificate.rational_sign {a : ℝ} (c : RootCertificate a) (q : ℚ)
    (hq : (q : ℝ) ∈ Set.Icc (c.lower : ℝ) (c.upper : ℝ)) :
    c.polynomial.eval q ≤ 0 ↔ (q : ℝ) ≤ a := by
  have he : (realPoly c.polynomial).eval (q : ℝ) = ((c.polynomial.eval q : ℚ) : ℝ) := by
    simp only [realPoly, Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply (algebraMap ℚ ℝ) q
  have h := c.monotone.le_iff_le hq ⟨c.lower_lt.le, c.lt_upper.le⟩
  rw [c.root, he] at h
  exact (by exact_mod_cast h)

/-- Each step performs exact rational polynomial evaluation and a rational comparison. -/
def bisectStep (p : ℚ[X]) (v : ℚ × ℚ) : ℚ × ℚ :=
  let m := (v.1 + v.2) / 2
  if p.eval m ≤ 0 then (m, v.2) else (v.1, m)

def bisect (p : ℚ[X]) (l u : ℚ) : ℕ → ℚ × ℚ
  | 0 => (l, u)
  | k + 1 => bisectStep p (bisect p l u k)

/-- Rational bisection retains the intended root and stays in its fixed isolating interval. -/
theorem RootCertificate.bisect_contains {a : ℝ} (c : RootCertificate a) (k : ℕ) :
    let v := bisect c.polynomial c.lower c.upper k
    (c.lower : ℝ) ≤ v.1 ∧ (v.1 : ℝ) ≤ a ∧ a ≤ (v.2 : ℝ) ∧ (v.2 : ℝ) ≤ c.upper := by
  induction k with
  | zero => exact ⟨le_rfl, c.lower_lt.le, c.lt_upper.le, le_rfl⟩
  | succ k ih =>
      dsimp only at ih ⊢
      let v := bisect c.polynomial c.lower c.upper k
      have hl : (v.1 : ℝ) ≤ a := ih.2.1
      have hu : a ≤ (v.2 : ℝ) := ih.2.2.1
      have hm : (((v.1 + v.2) / 2 : ℚ) : ℝ) = ((v.1 : ℝ) + (v.2 : ℝ)) / 2 := by push_cast; rfl
      have hi : (((v.1 + v.2) / 2 : ℚ) : ℝ) ∈ Set.Icc (c.lower : ℝ) (c.upper : ℝ) := by
        rw [hm]
        constructor <;> linarith [ih.1, ih.2.2.2]
      change (c.lower : ℝ) ≤ (bisectStep c.polynomial v).1 ∧
        ((bisectStep c.polynomial v).1 : ℝ) ≤ a ∧
        a ≤ ((bisectStep c.polynomial v).2 : ℝ) ∧
        ((bisectStep c.polynomial v).2 : ℝ) ≤ c.upper
      dsimp only [bisectStep]
      split_ifs with h
      · have hh := (c.rational_sign _ hi).mp h
        exact ⟨by rw [hm]; linarith [ih.1], hh, hu, ih.2.2.2⟩
      · have hh : a < (((v.1 + v.2) / 2 : ℚ) : ℝ) := lt_of_not_ge (fun hq => h ((c.rational_sign _ hi).mpr hq))
        exact ⟨ih.1, hl, hh.le, by rw [hm]; linarith [ih.2.2.2]⟩

/-- Width halves exactly, independently of the sign branch. -/
theorem bisect_width (p : ℚ[X]) (l u : ℚ) (k : ℕ) :
    (bisect p l u k).2 - (bisect p l u k).1 = (u - l) / 2 ^ k := by
  induction k with
  | zero => simp [bisect]
  | succ k ih =>
      simp only [bisect, bisectStep]
      split_ifs <;> dsimp only <;> rw [pow_succ]
      all_goals
        calc
          _ = ((bisect p l u k).2 - (bisect p l u k).1) / 2 := by ring
          _ = _ := by rw [ih]; ring

/-- The lower rational endpoint approximates the algebraic number with
absolute error at most the original rational width times 2⁻ᵏ. -/
theorem RootCertificate.bisect_error {a : ℝ} (c : RootCertificate a) (k : ℕ) :
    |((bisect c.polynomial c.lower c.upper k).1 : ℝ) - a| ≤
      ((c.upper - c.lower : ℚ) : ℝ) / (2 : ℝ) ^ k := by
  have h := c.bisect_contains k
  have hw := congrArg (fun q : ℚ => (q : ℝ)) (bisect_width c.polynomial c.lower c.upper k)
  push_cast at hw ⊢
  rw [abs_of_nonpos (sub_nonpos.mpr h.2.1)]
  linarith [h.2.2.1]

/-- Real and imaginary parts of an algebraic complex number are algebraic;
conjugation is used only in this mathematical existence proof. -/
theorem algebraic_re_im (z : ℂ) (hz : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ z.re ∧ IsAlgebraic ℚ z.im := by
  have hc : IsAlgebraic ℚ (starRingEnd ℂ z) :=
    hz.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
  have hhalf : IsAlgebraic ℚ (1 / 2 : ℂ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (x := (1 / 2 : ℚ)))
  have hre : IsAlgebraic ℚ (z.re : ℂ) := by
    have h := (hz.add hc).mul hhalf
    convert h using 1 <;> apply Complex.ext <;> simp <;> ring
  have him : IsAlgebraic ℚ (z.im : ℂ) := by
    have h := ((hz.sub hc).mul (Complex.isIntegral_I ℚ).isAlgebraic.neg).mul hhalf
    convert h using 1 <;> apply Complex.ext <;> simp <;> ring
  exact ⟨(isAlgebraic_algebraMap_iff (R := ℚ) (S := ℝ) Complex.ofReal_injective).mp hre,
    (isAlgebraic_algebraMap_iff (R := ℚ) (S := ℝ) Complex.ofReal_injective).mp him⟩

/-- The finite library basis supplies actual fixed real and imaginary root certificates. -/
def basisRealCertificate (G : Library) (i : Fin G.fieldDimension) :
    RootCertificate (G.fieldBasis i : ℂ).re :=
  Classical.choice (exists_rootCertificate _ (algebraic_re_im _
    (G.isAlgebraic_of_mem_fixedField (G.fieldBasis i).property)).1)

def basisImagCertificate (G : Library) (i : Fin G.fieldDimension) :
    RootCertificate (G.fieldBasis i : ℂ).im :=
  Classical.choice (exists_rootCertificate _ (algebraic_re_im _
    (G.isAlgebraic_of_mem_fixedField (G.fieldBasis i).property)).2)

/-- Fixed-degree rational linear combinations inherit the bisection error. -/
theorem linearCombination_error {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (c : ∀ i, RootCertificate (a i)) (q : ι → ℚ) (k : ℕ) :
    |((∑ i, q i * (bisect (c i).polynomial (c i).lower (c i).upper k).1 : ℚ) : ℝ) -
        ∑ i, (q i : ℝ) * a i| ≤
      (∑ i, |(q i : ℝ)| * (((c i).upper - (c i).lower : ℚ) : ℝ)) / (2 : ℝ) ^ k := by
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [Rat.cast_sub] using (c i).bisect_error k) (abs_nonneg _)

/-- Actual field real-part approximation, computed from rational coordinates and
fixed real algebraic bisection data. -/
def approximateReal (G : Library) (x : G.fixedField) (k : ℕ) : ℚ :=
  ∑ i, G.fieldCoordinates x i *
    (bisect (basisRealCertificate G i).polynomial
      (basisRealCertificate G i).lower (basisRealCertificate G i).upper k).1

def approximateImag (G : Library) (x : G.fixedField) (k : ℕ) : ℚ :=
  ∑ i, G.fieldCoordinates x i *
    (bisect (basisImagCertificate G i).polynomial
      (basisImagCertificate G i).lower (basisImagCertificate G i).upper k).1

private theorem field_expansion (G : Library) (x : G.fixedField) :
    (x : ℂ) = ∑ i, (G.fieldCoordinates x i : ℂ) * (G.fieldBasis i : ℂ) := by
  have h := congrArg (fun z : G.fixedField => (z : ℂ)) (G.fieldBasis.sum_equivFun x)
  simpa [Library.fieldCoordinates, Algebra.smul_def] using h.symm

theorem approximateReal_error (G : Library) (x : G.fixedField) (k : ℕ) :
    |(approximateReal G x k : ℝ) - (x : ℂ).re| ≤
      (∑ i, |(G.fieldCoordinates x i : ℝ)| *
        (((basisRealCertificate G i).upper - (basisRealCertificate G i).lower : ℚ) : ℝ)) /
          (2 : ℝ) ^ k := by
  have h := linearCombination_error (fun i => (G.fieldBasis i : ℂ).re)
    (basisRealCertificate G) (G.fieldCoordinates x) k
  have he := congrArg Complex.re (field_expansion G x)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ratCast_re,
    Complex.ratCast_im, zero_mul, sub_zero] at he
  rw [he]
  exact h

theorem approximateImag_error (G : Library) (x : G.fixedField) (k : ℕ) :
    |(approximateImag G x k : ℝ) - (x : ℂ).im| ≤
      (∑ i, |(G.fieldCoordinates x i : ℝ)| *
        (((basisImagCertificate G i).upper - (basisImagCertificate G i).lower : ℚ) : ℝ)) /
          (2 : ℝ) ^ k := by
  have h := linearCombination_error (fun i => (G.fieldBasis i : ℂ).im)
    (basisImagCertificate G) (G.fieldCoordinates x) k
  have he := congrArg Complex.im (field_expansion G x)
  simp only [Complex.im_sum, Complex.mul_im, Complex.ratCast_re,
    Complex.ratCast_im, zero_mul, add_zero] at he
  rw [he]
  exact h

/-- A complex value whose two components are the explicitly computed rationals. -/
def approximateComplex (G : Library) (x : G.fixedField) (k : ℕ) : ℂ :=
  (approximateReal G x k : ℂ) + (approximateImag G x k : ℂ) * Complex.I

def errorWeight (G : Library) (x : G.fixedField) : ℝ :=
  (∑ i, |(G.fieldCoordinates x i : ℝ)| *
    (((basisRealCertificate G i).upper - (basisRealCertificate G i).lower : ℚ) : ℝ)) +
  (∑ i, |(G.fieldCoordinates x i : ℝ)| *
    (((basisImagCertificate G i).upper - (basisImagCertificate G i).lower : ℚ) : ℝ))

theorem approximateComplex_error (G : Library) (x : G.fixedField) (k : ℕ) :
    ‖approximateComplex G x k - (x : ℂ)‖ ≤ errorWeight G x / (2 : ℝ) ^ k := by
  have h := Complex.norm_le_abs_re_add_abs_im (approximateComplex G x k - (x : ℂ))
  simp only [approximateComplex, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ratCast_re,
    Complex.ratCast_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
    zero_sub, add_zero, zero_add, neg_zero] at h
  apply h.trans
  simpa only [errorWeight, add_div] using
    (add_le_add (approximateReal_error G x k) (approximateImag_error G x k))

/-- Modulus is Lipschitz; this is an error estimate, not an algorithm computing
the real square root in the norm of the rational complex approximant. -/
theorem approximateComplex_modulus_error (G : Library) (x : G.fixedField) (k : ℕ) :
    |‖approximateComplex G x k‖ - ‖(x : ℂ)‖| ≤ errorWeight G x / (2 : ℝ) ^ k :=
  (abs_norm_sub_norm_le _ _).trans (approximateComplex_error G x k)

end FixedAlgebraicApproximation
end AmplitudeNorm
