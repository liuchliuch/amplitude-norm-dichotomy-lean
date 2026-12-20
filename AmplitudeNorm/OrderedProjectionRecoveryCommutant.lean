import AmplitudeNorm.OrderedProjectionRecoverySum

/-! A self-adjoint commutant preserves the actual support projection.
No positivity or projection assumption on the supported matrix is needed. -/
noncomputable section
namespace AmplitudeNorm.OrderedProjectionRecovery

variable {𝕜 n I : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- A Hermitian matrix commuting with B commutes with the orthogonal
projection onto range B. This is an actual matrix multiplication identity. -/
theorem range_projection_commute (B D : Matrix n n 𝕜)
    (hD : D.IsHermitian) (hDB : D * B = B * D) :
    projectionMatrix (LinearMap.range B.toEuclideanLin) * D =
      D * projectionMatrix (LinearMap.range B.toEuclideanLin) := by
  let K := LinearMap.range B.toEuclideanLin
  have hcomm := congrArg (fun M : Matrix n n 𝕜 => M.toEuclideanLin) hDB
  simp only [Matrix.toLpLin_mul_same] at hcomm
  have hK : ∀ v ∈ K, D.toEuclideanLin v ∈ K := by
    rintro v ⟨w, rfl⟩
    refine ⟨D.toEuclideanLin w, ?_⟩
    exact (congrArg (fun T : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n => T w) hcomm).symm
  have hsym : D.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hD
  exact projectionMatrix_commute K D
    (commute_starProjection_of_reducing K D.toEuclideanLin hK
      (orthogonal_invariant D.toEuclideanLin hsym K hK))

/-- Separate commutation with the summands gives support commutation. -/
theorem sum_range_projection_commute [Fintype I]
    (P : I → Matrix n n 𝕜) (D : Matrix n n 𝕜)
    (hD : D.IsHermitian) (hDP : ∀ i, D * P i = P i * D) :
    projectionMatrix (LinearMap.range (∑ i, P i).toEuclideanLin) * D =
      D * projectionMatrix (LinearMap.range (∑ i, P i).toEuclideanLin) := by
  apply range_projection_commute _ D hD
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => hDP i)

/-- Cross-class commutation with every difference implies commutation with
the support matrix of the entire ordered-projection class. -/
theorem ordered_support_commute [Fintype I]
    (a b : I → Matrix n n 𝕜)
    (h : OrderedFamilies (fun i => (a i).toEuclideanLin) (fun i => (b i).toEuclideanLin))
    (D : Matrix n n 𝕜) (hD : D.IsHermitian)
    (hDP : ∀ i, D * (a i - b i) = (a i - b i) * D) :
    supportProjectionMatrix a b * D = D * supportProjectionMatrix a b := by
  rw [supportProjectionMatrix_eq_sum_range h]
  exact sum_range_projection_commute _ D hD hDP

end AmplitudeNorm.OrderedProjectionRecovery
