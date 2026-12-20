import AmplitudeNorm.AlgebraicDataField
import AmplitudeNorm.FixedAlgebraicApproximation

/-! Fixed algebraic approximation for a numerical data field, independent of physical gates. -/
noncomputable section
open scoped BigOperators
namespace AmplitudeNorm
namespace DataFieldApproximation
open FixedAlgebraicApproximation

/-- The finite library basis supplies actual fixed real and imaginary root certificates. -/
def basisRealCertificate (G : AlgebraicDataField) (i : Fin G.fieldDimension) :
    RootCertificate (G.fieldBasis i : ℂ).re :=
  Classical.choice (exists_rootCertificate _ (algebraic_re_im _
    (G.isAlgebraic_of_mem_fixedField (G.fieldBasis i).property)).1)

def basisImagCertificate (G : AlgebraicDataField) (i : Fin G.fieldDimension) :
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
def approximateReal (G : AlgebraicDataField) (x : G.fixedField) (k : ℕ) : ℚ :=
  ∑ i, G.fieldCoordinates x i *
    (bisect (basisRealCertificate G i).polynomial
      (basisRealCertificate G i).lower (basisRealCertificate G i).upper k).1

def approximateImag (G : AlgebraicDataField) (x : G.fixedField) (k : ℕ) : ℚ :=
  ∑ i, G.fieldCoordinates x i *
    (bisect (basisImagCertificate G i).polynomial
      (basisImagCertificate G i).lower (basisImagCertificate G i).upper k).1

private theorem field_expansion (G : AlgebraicDataField) (x : G.fixedField) :
    (x : ℂ) = ∑ i, (G.fieldCoordinates x i : ℂ) * (G.fieldBasis i : ℂ) := by
  have h := congrArg (fun z : G.fixedField => (z : ℂ)) (G.fieldBasis.sum_equivFun x)
  simpa [AlgebraicDataField.fieldCoordinates, Algebra.smul_def] using h.symm

theorem approximateReal_error (G : AlgebraicDataField) (x : G.fixedField) (k : ℕ) :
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

theorem approximateImag_error (G : AlgebraicDataField) (x : G.fixedField) (k : ℕ) :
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
def approximateComplex (G : AlgebraicDataField) (x : G.fixedField) (k : ℕ) : ℂ :=
  (approximateReal G x k : ℂ) + (approximateImag G x k : ℂ) * Complex.I

def errorWeight (G : AlgebraicDataField) (x : G.fixedField) : ℝ :=
  (∑ i, |(G.fieldCoordinates x i : ℝ)| *
    (((basisRealCertificate G i).upper - (basisRealCertificate G i).lower : ℚ) : ℝ)) +
  (∑ i, |(G.fieldCoordinates x i : ℝ)| *
    (((basisImagCertificate G i).upper - (basisImagCertificate G i).lower : ℚ) : ℝ))

theorem approximateComplex_error (G : AlgebraicDataField) (x : G.fixedField) (k : ℕ) :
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
theorem approximateComplex_modulus_error (G : AlgebraicDataField) (x : G.fixedField) (k : ℕ) :
    |‖approximateComplex G x k‖ - ‖(x : ℂ)‖| ≤ errorWeight G x / (2 : ℝ) ^ k :=
  (abs_norm_sub_norm_le _ _).trans (approximateComplex_error G x k)

end DataFieldApproximation
end AmplitudeNorm
