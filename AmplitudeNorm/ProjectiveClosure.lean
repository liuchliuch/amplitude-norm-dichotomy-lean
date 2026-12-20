import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix

/-!
# Lifting projective closure to scalar-saturated matrix closure

The quotient topology and openness of the quotient projection are used, rather
than assuming a lifting property. The scalar saturation is exactly the center
saturation of GL. Determinant normalization and the operator-block coordinate
bridge are separate from this topological result.
-/
namespace AmplitudeNorm.ProjectiveClosure
open scoped MatrixGroups

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
  [TopologicalSpace K] [IsTopologicalRing K]

/-- The standard quotient topology on the mathlib projective general linear group. -/
instance : TopologicalSpace PGL(n, K) :=
  inferInstanceAs (TopologicalSpace (GL n K ⧸ Subgroup.center (GL n K)))

/-- Projection from GL onto its quotient by the center is an open map. -/
theorem projective_open : IsOpenMap (Matrix.ProjGenLinGroup.mk : GL n K → PGL(n, K)) :=
  QuotientGroup.isOpenMap_coe

/-- Projective closure lifts to closure of nonzero scalar multiples in GL. -/
theorem closure_scalar_saturation (S : Set (GL n K)) (F : GL n K)
    (hF : Matrix.ProjGenLinGroup.mk F ∈ closure (Matrix.ProjGenLinGroup.mk '' S)) :
    F ∈ closure {B : GL n K | ∃ A ∈ S, ∃ c : Kˣ,
      A * Matrix.GeneralLinearGroup.scalar n c = B} := by
  have heq : (Matrix.ProjGenLinGroup.mk : GL n K → PGL(n, K)) ⁻¹'
      (Matrix.ProjGenLinGroup.mk '' S) =
      {B : GL n K | ∃ A ∈ S, ∃ c : Kˣ,
        A * Matrix.GeneralLinearGroup.scalar n c = B} := by
    ext B
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq,
      Matrix.ProjGenLinGroup.mk_eq_mk_iff]
  have hc := projective_open.preimage_closure_eq_closure_preimage
    (show Continuous (Matrix.ProjGenLinGroup.mk : GL n K → PGL(n, K)) from
      QuotientGroup.continuous_mk) (Matrix.ProjGenLinGroup.mk '' S)
  rw [heq] at hc
  exact hc ▸ hF

/-- The same lifting statement after forgetting invertibility, in the
ordinary entrywise topology on matrices. Every scalar in the saturation is nonzero. -/
theorem matrix_closure_scalar_saturation (S : Set (GL n K)) (F : GL n K)
    (hF : Matrix.ProjGenLinGroup.mk F ∈ closure (Matrix.ProjGenLinGroup.mk '' S)) :
    (F : Matrix n n K) ∈ closure {B : Matrix n n K |
      ∃ A ∈ S, ∃ c : K, c ≠ 0 ∧ c • (A : Matrix n n K) = B} := by
  have h := closure_scalar_saturation S F hF
  have hc : Continuous (fun A : GL n K => (A : Matrix n n K)) := Units.continuous_val
  have hm := image_closure_subset_closure_image hc (Set.mem_image_of_mem _ h)
  apply (closure_mono ?_) hm
  rintro B ⟨C, ⟨A, hA, c, rfl⟩, rfl⟩
  refine ⟨A, hA, c, c.ne_zero, ?_⟩
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar]
  ext i j
  simp [Matrix.mul_diagonal, mul_comm]

end AmplitudeNorm.ProjectiveClosure
