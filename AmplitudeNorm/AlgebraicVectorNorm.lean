import AmplitudeNorm.CliffordAlgebraic
import Mathlib.Analysis.InnerProductSpace.PiL2


/-! Finite algebraic vectors have algebraic Euclidean norms and algebraic unit
normalizations. These are fixed resource data, not physical operations. -/
namespace AmplitudeNorm.AlgebraicVectorNorm

theorem euclidean_norm_algebraic {ι : Type*} [Fintype ι]
    (v : ι → ℂ) (hv : ∀ i, IsAlgebraic ℚ (v i)) :
    IsAlgebraic ℚ ((‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ : ℝ) : ℂ) := by
  have hs : IsAlgebraic ℚ (∑ i, v i * star (v i)) :=
    CliffordAlgebraic.algebraic_sum _ _ (fun i _ =>
      (hv i).mul ((hv i).algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom))
  have he : ∑ i, v i * star (v i) =
      (((‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ : ℝ) : ℂ))^2 := by
    rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simpa only [WithLp.ofLp_toLp, Complex.ofReal_pow, Complex.star_def] using Complex.mul_conj' (v i)
  rw [he] at hs
  exact hs.of_pow (by norm_num)

noncomputable def normalized {ι : Type*} [Fintype ι] (v : ι → ℂ) : ι → ℂ :=
  fun i => v i / (‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ : ℂ)

theorem normalized_algebraic {ι : Type*} [Fintype ι]
    (v : ι → ℂ) (hv : ∀ i, IsAlgebraic ℚ (v i)) (i : ι) :
    IsAlgebraic ℚ (normalized v i) :=
  CliffordAlgebraic.algebraic_div (hv i) (euclidean_norm_algebraic v hv)

theorem normalized_norm {ι : Type*} [Fintype ι]
    (v : ι → ℂ) (hv : v ≠ 0) :
    ‖(WithLp.toLp 2 (normalized v) : EuclideanSpace ℂ ι)‖ = 1 := by
  have hn : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro hz
    apply hv
    exact congrArg WithLp.ofLp hz
  have he : normalized v =
      ((‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ : ℂ)⁻¹) • v := by
    funext i
    simp [normalized, div_eq_mul_inv, mul_comm]
  rw [he, WithLp.toLp_smul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn]

end AmplitudeNorm.AlgebraicVectorNorm
