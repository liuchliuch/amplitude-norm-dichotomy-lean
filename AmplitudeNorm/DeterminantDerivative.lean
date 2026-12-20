import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic

namespace AmplitudeNorm.DeterminantDerivative
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

noncomputable def determinantMultilinear :
    ContinuousMultilinearMap 𝕜 (fun _ : ι => ι → 𝕜) 𝕜 where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := by
    change Continuous (fun M : ι → ι → 𝕜 => Matrix.det M)
    fun_prop

@[simp] theorem determinantMultilinear_apply (M : Matrix ι ι 𝕜) :
    determinantMultilinear M = M.det := rfl

theorem det_update_one (j : ι) (v : ι → 𝕜) :
    (Matrix.of (Function.update (fun i j => (1 : Matrix ι ι 𝕜) i j) j v)).det = v j := by
  have hv : (∑ k : ι, (v k) • (1 : Matrix ι ι 𝕜) k) = v := by
    ext i
    simp [Matrix.one_apply]
  have h := Matrix.det_updateRow_sum (1 : Matrix ι ι 𝕜) j v
  rw [hv] at h
  simpa [Matrix.updateRow, Matrix.det_one] using h

@[simp] theorem determinant_derivative_one_apply (M : Matrix ι ι 𝕜) :
    (determinantMultilinear (ι := ι) (𝕜 := 𝕜)).linearDeriv (fun i j => (1 : Matrix ι ι 𝕜) i j) (fun i j => M i j) = Matrix.trace M := by
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  change (∑ i, (Matrix.of (Function.update (fun i j => (1 : Matrix ι ι 𝕜) i j) i (fun j => M i j))).det) = _
  simp only [det_update_one, Matrix.trace, Matrix.diag]

theorem hasFDerivAt_det_one :
    HasFDerivAt (fun M : ι → ι → 𝕜 => Matrix.det M)
      ((determinantMultilinear (ι := ι) (𝕜 := 𝕜)).linearDeriv
        (fun i j => (1 : Matrix ι ι 𝕜) i j)) (fun i j => (1 : Matrix ι ι 𝕜) i j) :=
  (determinantMultilinear (ι := ι) (𝕜 := 𝕜)).hasFDerivAt (fun i j => (1 : Matrix ι ι 𝕜) i j)
section OperatorNorm
open scoped Matrix.Norms.L2Operator

noncomputable def matrixRows : Matrix ι ι ℂ →L[ℂ] (ι → ι → ℂ) where
  toFun M i j := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

noncomputable def traceDerivative : Matrix ι ι ℂ →L[ℂ] ℂ :=
  (determinantMultilinear (ι := ι) (𝕜 := ℂ)).linearDeriv
    (fun i j => (1 : Matrix ι ι ℂ) i j) |>.comp matrixRows

@[simp] theorem traceDerivative_apply (M : Matrix ι ι ℂ) :
    traceDerivative M = Matrix.trace M := by
  exact determinant_derivative_one_apply M

/-- The actual operator-norm determinant derivative at I is trace. -/
theorem hasFDerivAt_det_one_operator :
    HasFDerivAt (Matrix.det : Matrix ι ι ℂ → ℂ) traceDerivative 1 := by
  exact hasFDerivAt_det_one.comp (1 : Matrix ι ι ℂ) (matrixRows.hasFDerivAt)

end OperatorNorm
end AmplitudeNorm.DeterminantDerivative
