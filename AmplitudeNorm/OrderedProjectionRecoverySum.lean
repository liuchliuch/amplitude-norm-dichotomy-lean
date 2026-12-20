import AmplitudeNorm.OrderedProjectionRecoverySupport

/-! The support of the finite sum of ordered projection differences.
The sum is not asserted to commute with the families; its support projection does. -/
noncomputable section
namespace AmplitudeNorm.OrderedProjectionRecovery
open scoped InnerProductSpace
variable {𝕜 E I : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

namespace OrderedFamilies
variable {a b : I → E →ₗ[𝕜] E} (h : OrderedFamilies a b)
include h

theorem difference_square (i : I) :
    (a i - b i) * (a i - b i) = a i - b i := by
  rw [sub_mul, mul_sub, mul_sub, h.square_a, h.absorb_ab, h.absorb_ba, h.square_b]
  abel

theorem difference_quadratic (i : I) (v : E) :
    inner 𝕜 v ((a i - b i) v) =
      inner 𝕜 ((a i - b i) v) ((a i - b i) v) := by
  rw [(h.symmetric_a i).sub (h.symmetric_b i)]
  exact congrArg (inner 𝕜 v)
    (congrArg (fun t : E →ₗ[𝕜] E => t v) (h.difference_square i)).symm

variable [Fintype I]

/-- Positivity prevents cancellation among ordered projection differences. -/
theorem sum_difference_ker :
    LinearMap.ker (∑ i, (a i - b i)) = agreement a b := by
  ext v
  rw [LinearMap.mem_ker, mem_agreement]
  constructor
  · intro hv
    have hsum : ∑ i, RCLike.re (inner 𝕜 ((a i - b i) v) ((a i - b i) v)) = 0 := by
      simp_rw [← h.difference_quadratic]
      rw [← map_sum, ← inner_sum]
      have hv' : ∑ i, (a i - b i) v = 0 := by simpa only [LinearMap.sum_apply] using hv
      rw [hv', inner_zero_right, map_zero]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) => inner_self_nonneg (𝕜 := 𝕜) (x := (a i - b i) v))).mp hsum
    intro i
    have hi := hz i (Finset.mem_univ i)
    have hn : (a i - b i) v = 0 := re_inner_self_nonpos.mp (le_of_eq hi)
    exact sub_eq_zero.mp hn
  · intro hv
    simp only [LinearMap.sum_apply, LinearMap.sub_apply, hv, sub_self, Finset.sum_const_zero]

/-- In finite dimension the range of the positive difference sum is exactly Kᗮ. -/
theorem sum_difference_range [FiniteDimensional 𝕜 E] :
    LinearMap.range (∑ i, (a i - b i)) = (agreement a b)ᗮ := by
  have hs : (∑ i, (a i - b i)).IsSymmetric := by
    exact LinearMap.isSymmetric_sum _ (fun i _ => (h.symmetric_a i).sub (h.symmetric_b i))
  rw [← h.sum_difference_ker, LinearMap.orthogonal_ker, hs.adjoint_eq]

/-- The range of the sum is invariant under every member of each original family. -/
theorem sum_difference_range_invariant [FiniteDimensional 𝕜 E] (i : I) :
    (∀ v ∈ LinearMap.range (∑ j, (a j - b j)), a i v ∈ LinearMap.range (∑ j, (a j - b j))) ∧
    (∀ v ∈ LinearMap.range (∑ j, (a j - b j)), b i v ∈ LinearMap.range (∑ j, (a j - b j))) := by
  rw [h.sum_difference_range]
  exact ⟨(h.reducing i).2.1, (h.reducing i).2.2.2⟩

end OrderedFamilies
section Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [Fintype I]
variable {a b : I → Matrix n n 𝕜}
    (h : OrderedFamilies (fun i => (a i).toEuclideanLin) (fun i => (b i).toEuclideanLin))
include h

/-- Literal matrix sum: its kernel is the common agreement space. -/
theorem matrix_sum_difference_ker :
    LinearMap.ker (∑ i, (a i - b i)).toEuclideanLin = matrixAgreement a b := by
  simp only [map_sum, map_sub, matrixAgreement]
  exact h.sum_difference_ker

/-- Literal matrix sum: its range is the orthogonal complement of agreement. -/
theorem matrix_sum_difference_range :
    LinearMap.range (∑ i, (a i - b i)).toEuclideanLin = (matrixAgreement a b)ᗮ := by
  simp only [map_sum, map_sub, matrixAgreement]
  exact h.sum_difference_range

/-- Identifies the previously constructed matrix with the actual support
projection onto the range of the finite sum of differences. -/
theorem supportProjectionMatrix_eq_sum_range :
    supportProjectionMatrix a b =
      projectionMatrix (LinearMap.range (∑ i, (a i - b i)).toEuclideanLin) := by
  rw [matrix_sum_difference_range h]
  rfl

/-- The support projection of the finite positive sum commutes with both
families, even though the sum itself need not commute with them. -/
theorem matrix_sum_support_commute (i : I) :
    let S := projectionMatrix (LinearMap.range (∑ j, (a j - b j)).toEuclideanLin)
    S * a i = a i * S ∧ S * b i = b i * S := by
  dsimp only
  rw [← supportProjectionMatrix_eq_sum_range h]
  exact ⟨supportProjectionMatrix_commute_a h i, supportProjectionMatrix_commute_b h i⟩

end Matrix
end AmplitudeNorm.OrderedProjectionRecovery
