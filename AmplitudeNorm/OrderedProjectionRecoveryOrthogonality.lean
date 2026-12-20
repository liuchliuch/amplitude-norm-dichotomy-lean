import AmplitudeNorm.OrderedProjectionRecoverySum

/-! Orthogonality of actual support projections for cross-annihilating classes. -/
noncomputable section
namespace AmplitudeNorm.OrderedProjectionRecovery
open scoped InnerProductSpace
variable {𝕜 n I J : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- If a Hermitian matrix annihilates another matrix, their ranges have
orthogonal support projections. The second matrix need not be Hermitian. -/
theorem range_projections_mul_eq_zero (A B : Matrix n n 𝕜)
    (hA : A.IsHermitian) (hAB : A * B = 0) :
    projectionMatrix (LinearMap.range A.toEuclideanLin) *
        projectionMatrix (LinearMap.range B.toEuclideanLin) = 0 ∧
      projectionMatrix (LinearMap.range B.toEuclideanLin) *
        projectionMatrix (LinearMap.range A.toEuclideanLin) = 0 := by
  let K := LinearMap.range A.toEuclideanLin
  let L := LinearMap.range B.toEuclideanLin
  have hz := congrArg (fun M : Matrix n n 𝕜 => M.toEuclideanLin) hAB
  simp only [Matrix.toLpLin_mul_same, map_zero] at hz
  have hsym : A.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have horth : ∀ v ∈ L, v ∈ Kᗮ := by
    rintro v ⟨w, rfl⟩
    apply (K.mem_orthogonal _).mpr
    rintro u ⟨z, rfl⟩
    rw [hsym]
    have hw : A.toEuclideanLin (B.toEuclideanLin w) = 0 :=
      congrArg (fun T : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n => T w) hz
    rw [hw, inner_zero_right]
  have hKL : projectionMatrix K * projectionMatrix L = 0 := by
    apply Matrix.toEuclideanLin.injective
    simp only [Matrix.toLpLin_mul_same, projectionMatrix_toEuclideanLin, map_zero]
    apply LinearMap.ext
    intro v
    exact K.starProjection_apply_eq_zero_iff.mpr
      (horth _ (L.starProjection_apply_mem v))
  refine ⟨hKL, ?_⟩
  have h := congrArg Matrix.conjTranspose hKL
  simpa only [Matrix.conjTranspose_mul, (projectionMatrix_hermitian K).eq,
    (projectionMatrix_hermitian L).eq, Matrix.conjTranspose_zero] using h

/-- Two finite classes of pairwise cross-annihilating matrices have
orthogonal support sectors. Only the first class needs to be Hermitian. -/
theorem sum_range_projections_mul_eq_zero [Fintype I] [Fintype J]
    (P : I → Matrix n n 𝕜) (Q : J → Matrix n n 𝕜)
    (hP : ∀ i, (P i).IsHermitian) (hPQ : ∀ i j, P i * Q j = 0) :
    projectionMatrix (LinearMap.range (∑ i, P i).toEuclideanLin) *
        projectionMatrix (LinearMap.range (∑ j, Q j).toEuclideanLin) = 0 ∧
      projectionMatrix (LinearMap.range (∑ j, Q j).toEuclideanLin) *
        projectionMatrix (LinearMap.range (∑ i, P i).toEuclideanLin) = 0 := by
  apply range_projections_mul_eq_zero
  · show (∑ i, P i).conjTranspose = ∑ i, P i
    simp only [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun i _ => (hP i).eq)
  · simp only [Matrix.sum_mul, Matrix.mul_sum]
    simp only [hPQ, Finset.sum_const_zero]

end AmplitudeNorm.OrderedProjectionRecovery
