import AmplitudeNorm.OrderedProjectionRecovery
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Actual orthogonal support projections for ordered agreement families.
The complement projection supports every difference and commutes with both
families. These are decomposition tools, not a product-column conclusion. -/
noncomputable section
namespace AmplitudeNorm.OrderedProjectionRecovery
open scoped InnerProductSpace
variable {𝕜 E I : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Reduction implies commutation with the actual orthogonal projection. -/
theorem commute_starProjection_of_reducing (K : Submodule 𝕜 E)
    [K.HasOrthogonalProjection] (T : E →ₗ[𝕜] E)
    (hK : ∀ v ∈ K, T v ∈ K) (hKo : ∀ v ∈ Kᗮ, T v ∈ Kᗮ) :
    (K.starProjection : E →ₗ[𝕜] E) * T = T * (K.starProjection : E →ₗ[𝕜] E) := by
  apply LinearMap.ext
  intro v
  apply K.eq_starProjection_of_mem_orthogonal
  · exact hK _ (K.starProjection_apply_mem v)
  · simpa only [map_sub, Module.End.mul_apply, ContinuousLinearMap.coe_coe] using hKo _ (K.sub_starProjection_mem_orthogonal v)

namespace OrderedFamilies
variable {a b : I → E →ₗ[𝕜] E} (h : OrderedFamilies a b)
variable [(agreement a b).HasOrthogonalProjection]
include h

theorem commute_agreementProjection_a (i : I) :
    ((agreement a b).starProjection : E →ₗ[𝕜] E) * a i =
      a i * ((agreement a b).starProjection : E →ₗ[𝕜] E) :=
  commute_starProjection_of_reducing _ _ (h.reducing i).1 (h.reducing i).2.1

theorem commute_agreementProjection_b (i : I) :
    ((agreement a b).starProjection : E →ₗ[𝕜] E) * b i =
      b i * ((agreement a b).starProjection : E →ₗ[𝕜] E) :=
  commute_starProjection_of_reducing _ _ (h.reducing i).2.2.1 (h.reducing i).2.2.2

omit h in
/-- Every difference vanishes on the agreement projection. -/
theorem difference_mul_agreementProjection (i : I) :
    (a i - b i) * ((agreement a b).starProjection : E →ₗ[𝕜] E) = 0 := by
  apply LinearMap.ext
  intro v
  change a i _ - b i _ = 0
  exact sub_eq_zero.mpr ((mem_agreement a b _).mp
    ((agreement a b).starProjection_apply_mem v) i)

end OrderedFamilies

section Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix of the canonical orthogonal projection onto a Euclidean subspace. -/
def projectionMatrix (K : Submodule 𝕜 (EuclideanSpace 𝕜 n)) : Matrix n n 𝕜 :=
  Matrix.toEuclideanLin.symm (K.starProjection : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n)

@[simp] theorem projectionMatrix_toEuclideanLin (K : Submodule 𝕜 (EuclideanSpace 𝕜 n)) :
    (projectionMatrix K).toEuclideanLin = K.starProjection :=
  Matrix.toEuclideanLin.apply_symm_apply _

theorem projectionMatrix_hermitian (K : Submodule 𝕜 (EuclideanSpace 𝕜 n)) :
    (projectionMatrix K).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, projectionMatrix_toEuclideanLin]
  exact K.starProjection_isSymmetric

theorem projectionMatrix_square (K : Submodule 𝕜 (EuclideanSpace 𝕜 n)) :
    projectionMatrix K * projectionMatrix K = projectionMatrix K := by
  apply Matrix.toEuclideanLin.injective
  simp only [Matrix.toLpLin_mul_same, projectionMatrix_toEuclideanLin]
  apply LinearMap.ext
  intro v
  exact K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem v)

theorem projectionMatrix_complement (K : Submodule 𝕜 (EuclideanSpace 𝕜 n)) :
    projectionMatrix Kᗮ = 1 - projectionMatrix K := by
  apply Matrix.toEuclideanLin.injective
  simp only [map_sub, Matrix.toLpLin_one, projectionMatrix_toEuclideanLin]
  exact congrArg ContinuousLinearMap.toLinearMap K.starProjection_orthogonal

/-- Conversion of operator commutation into literal matrix multiplication. -/
theorem projectionMatrix_commute (K : Submodule 𝕜 (EuclideanSpace 𝕜 n))
    (A : Matrix n n 𝕜)
    (h : (K.starProjection : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) * A.toEuclideanLin =
      A.toEuclideanLin * (K.starProjection : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n)) :
    projectionMatrix K * A = A * projectionMatrix K := by
  apply Matrix.toEuclideanLin.injective
  simpa only [Matrix.toLpLin_mul_same, projectionMatrix_toEuclideanLin, ← Module.End.mul_eq_comp] using h

/-- Agreement subspace for the literal finite matrices. -/
def matrixAgreement (a b : I → Matrix n n 𝕜) : Submodule 𝕜 (EuclideanSpace 𝕜 n) :=
  agreement (fun i => (a i).toEuclideanLin) (fun i => (b i).toEuclideanLin)

/-- Projection onto the subspace where all ordered projections agree. -/
def agreementProjectionMatrix (a b : I → Matrix n n 𝕜) : Matrix n n 𝕜 :=
  projectionMatrix (matrixAgreement a b)

/-- Projection onto the support of the family of differences. -/
def supportProjectionMatrix (a b : I → Matrix n n 𝕜) : Matrix n n 𝕜 :=
  projectionMatrix (matrixAgreement a b)ᗮ

variable {a b : I → Matrix n n 𝕜}
    (h : OrderedFamilies (fun i => (a i).toEuclideanLin) (fun i => (b i).toEuclideanLin))
include h

theorem agreementProjectionMatrix_commute_a (i : I) :
    agreementProjectionMatrix a b * a i = a i * agreementProjectionMatrix a b :=
  projectionMatrix_commute _ _ (h.commute_agreementProjection_a i)

theorem agreementProjectionMatrix_commute_b (i : I) :
    agreementProjectionMatrix a b * b i = b i * agreementProjectionMatrix a b :=
  projectionMatrix_commute _ _ (h.commute_agreementProjection_b i)

omit h in
theorem supportProjectionMatrix_eq_complement :
    supportProjectionMatrix a b = 1 - agreementProjectionMatrix a b :=
  projectionMatrix_complement _

theorem supportProjectionMatrix_commute_a (i : I) :
    supportProjectionMatrix a b * a i = a i * supportProjectionMatrix a b := by
  rw [supportProjectionMatrix_eq_complement, sub_mul, mul_sub, one_mul, mul_one,
    agreementProjectionMatrix_commute_a h]

theorem supportProjectionMatrix_commute_b (i : I) :
    supportProjectionMatrix a b * b i = b i * supportProjectionMatrix a b := by
  rw [supportProjectionMatrix_eq_complement, sub_mul, mul_sub, one_mul, mul_one,
    agreementProjectionMatrix_commute_b h]

omit h in
theorem difference_mul_agreementProjectionMatrix (i : I) :
    (a i - b i) * agreementProjectionMatrix a b = 0 := by
  apply Matrix.toEuclideanLin.injective
  simpa only [map_zero, map_sub, Matrix.toLpLin_mul_same, agreementProjectionMatrix, projectionMatrix_toEuclideanLin,
    ← Module.End.mul_eq_comp, matrixAgreement] using OrderedFamilies.difference_mul_agreementProjection
      (a := fun i => (a i).toEuclideanLin) (b := fun i => (b i).toEuclideanLin) i

omit h in
theorem difference_mul_supportProjectionMatrix (i : I) :
    (a i - b i) * supportProjectionMatrix a b = a i - b i := by
  rw [supportProjectionMatrix_eq_complement, mul_sub, mul_one,
    difference_mul_agreementProjectionMatrix, sub_zero]

theorem supportProjectionMatrix_mul_difference (i : I) :
    supportProjectionMatrix a b * (a i - b i) = a i - b i := by
  rw [mul_sub, supportProjectionMatrix_commute_a h, supportProjectionMatrix_commute_b h,
    ← sub_mul, difference_mul_supportProjectionMatrix]

end Matrix
end AmplitudeNorm.OrderedProjectionRecovery
