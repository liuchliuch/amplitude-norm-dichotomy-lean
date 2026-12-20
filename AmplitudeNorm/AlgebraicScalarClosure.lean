import AmplitudeNorm.ProjectiveAtlasClosure
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Topology.Instances.Rat

/-! Algebraic scalar normalizations can replace arbitrary complex scalars
without changing the closure of a supplied matrix family. This is an existence
statement; it does not provide a uniform algorithm for selecting the fixed alphabet. -/
namespace AmplitudeNorm.AlgebraicScalarClosure

noncomputable def gaussian (q : ℚ × ℚ) : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I

theorem gaussian_dense : DenseRange gaussian := by
  let f : ℝ × ℝ → ℂ := fun r => (r.1 : ℂ) + (r.2 : ℂ) * Complex.I
  have hf : Function.Surjective f := by
    intro z
    exact ⟨(z.re, z.im), Complex.re_add_im z⟩
  have hc : Continuous f := by fun_prop
  have hr := (Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))
  change DenseRange (fun q : ℚ × ℚ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I)
  simpa [f, gaussian, Function.comp_def] using hf.denseRange.comp hr hc

theorem gaussian_algebraic (q : ℚ × ℚ) : IsAlgebraic ℚ (gaussian q) := by
  apply IsAlgebraic.add
  · exact (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q.1)
  · exact (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q.2).mul (Complex.isIntegral_I ℚ).isAlgebraic

theorem algebraic_dense : Dense {z : ℂ | IsAlgebraic ℚ z} :=
  gaussian_dense.mono (by rintro z ⟨q, rfl⟩; exact gaussian_algebraic q)

theorem nonzero_mem_closure {c : ℂ} (hc : c ≠ 0) :
    c ∈ closure {z : ℂ | z ≠ 0 ∧ IsAlgebraic ℚ z} := by
  exact (isClosed_singleton.isOpen_compl.inter_closure)
    ⟨hc, algebraic_dense c⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- The same original matrix A can be retained while approximating its scalar
by nonzero algebraic scalars. -/
theorem scalar_mem_closure (A : Matrix n n ℂ) {c : ℂ} (hc : c ≠ 0) :
    c • A ∈ closure {B : Matrix n n ℂ | ∃ d : ℂ,
      d ≠ 0 ∧ IsAlgebraic ℚ d ∧ d • A = B} := by
  have hcont : Continuous (fun d : ℂ => d • A) := by fun_prop
  have h := image_closure_subset_closure_image hcont
    (Set.mem_image_of_mem _ (nonzero_mem_closure hc))
  apply (closure_mono ?_) h
  rintro B ⟨d, ⟨hd, ha⟩, rfl⟩
  exact ⟨d, hd, ha, rfl⟩

omit [Fintype n] [DecidableEq n] in
/-- Algebraic and arbitrary nonzero scalar saturation have identical closures. -/
theorem saturation_closure (S : Set (Matrix n n ℂ)) :
    closure {B : Matrix n n ℂ | ∃ A ∈ S, ∃ c : ℂ, c ≠ 0 ∧ c • A = B} =
    closure {B : Matrix n n ℂ | ∃ A ∈ S, ∃ c : ℂ,
      c ≠ 0 ∧ IsAlgebraic ℚ c ∧ c • A = B} := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    rintro B ⟨A, hA, c, hc, rfl⟩
    apply (closure_mono ?_) (scalar_mem_closure A hc)
    rintro B ⟨d, hd, ha, he⟩
    exact ⟨A, hA, d, hd, ha, he⟩
  · apply closure_mono
    rintro B ⟨A, hA, c, hc, _, he⟩
    exact ⟨A, hA, c, hc, he⟩

omit [Fintype n] [DecidableEq n] in
/-- Algebraicity of normalized physical entries follows from the scalar
choice and algebraicity of the original entries. -/
theorem normalized_entries_algebraic (A : Matrix n n ℂ) {c : ℂ}
    (hc : IsAlgebraic ℚ c) (hA : ∀ i j, IsAlgebraic ℚ (A i j)) :
    ∀ i j, IsAlgebraic ℚ ((c • A) i j) := by
  intro i j
  exact hc.mul (hA i j)

open scoped MatrixGroups
/-- The paper's projective SL closure yields the exact block-closure input
using algebraic nonzero scalar normalizations of the same original GL family. -/
theorem ideal_algebraic_block_closure
    (S : Set (GL (Option n) ℂ))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option n) ℂ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (a : EuclideanSpace ℂ n) :
    FiniteContractingAtlas.ideal (K := ℂ) a ∈
      closure (ProjectiveAtlasClosure.matrixBlocks ''
        {B : Matrix (Option n) (Option n) ℂ | ∃ A ∈ S, ∃ c : ℂ,
          c ≠ 0 ∧ IsAlgebraic ℚ c ∧ c • (A : Matrix (Option n) (Option n) ℂ) = B}) := by
  have h := ProjectiveAtlasClosure.ideal_block_closure_of_SL S hdense a
  apply (closure_minimal ?_ isClosed_closure) h
  rintro B ⟨M, ⟨A, hA, c, hc, rfl⟩, rfl⟩
  have hh := image_closure_subset_closure_image
    (ProjectiveAtlasClosure.continuous_matrixBlocks (ι := n) (𝕜 := ℂ))
    (Set.mem_image_of_mem _ (scalar_mem_closure (A : Matrix (Option n) (Option n) ℂ) hc))
  apply (closure_mono ?_) hh
  rintro C ⟨N, ⟨d, hd, halg, rfl⟩, rfl⟩
  exact ⟨_, ⟨A, hA, d, hd, halg, rfl⟩, rfl⟩

namespace RealCase

theorem algebraic_dense : Dense {z : ℝ | IsAlgebraic ℚ z} :=
  (Rat.denseRange_cast (𝕜 := ℝ)).mono (by
    rintro z ⟨q, rfl⟩
    exact isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q)

theorem nonzero_mem_closure {c : ℝ} (hc : c ≠ 0) :
    c ∈ closure {z : ℝ | z ≠ 0 ∧ IsAlgebraic ℚ z} := by
  exact (isClosed_singleton.isOpen_compl.inter_closure) ⟨hc, algebraic_dense c⟩

omit [Fintype n] [DecidableEq n] in
theorem scalar_mem_closure (A : Matrix n n ℝ) {c : ℝ} (hc : c ≠ 0) :
    c • A ∈ closure {B : Matrix n n ℝ | ∃ d : ℝ,
      d ≠ 0 ∧ IsAlgebraic ℚ d ∧ d • A = B} := by
  have hcont : Continuous (fun d : ℝ => d • A) := by fun_prop
  have h := image_closure_subset_closure_image hcont
    (Set.mem_image_of_mem _ (nonzero_mem_closure hc))
  apply (closure_mono ?_) h
  rintro B ⟨d, ⟨hd, ha⟩, rfl⟩
  exact ⟨d, hd, ha, rfl⟩

theorem ideal_algebraic_block_closure
    (S : Set (GL (Option n) ℝ))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option n) ℝ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (a : EuclideanSpace ℝ n) :
    FiniteContractingAtlas.ideal (K := ℝ) a ∈
      closure (ProjectiveAtlasClosure.matrixBlocks ''
        {B : Matrix (Option n) (Option n) ℝ | ∃ A ∈ S, ∃ c : ℝ,
          c ≠ 0 ∧ IsAlgebraic ℚ c ∧ c • (A : Matrix (Option n) (Option n) ℝ) = B}) := by
  have h := ProjectiveAtlasClosure.ideal_block_closure_of_SL S hdense a
  apply (closure_minimal ?_ isClosed_closure) h
  rintro B ⟨M, ⟨A, hA, c, hc, rfl⟩, rfl⟩
  have hh := image_closure_subset_closure_image
    (ProjectiveAtlasClosure.continuous_matrixBlocks (ι := n) (𝕜 := ℝ))
    (Set.mem_image_of_mem _ (scalar_mem_closure (A : Matrix (Option n) (Option n) ℝ) hc))
  apply (closure_mono ?_) hh
  rintro C ⟨N, ⟨d, hd, halg, rfl⟩, rfl⟩
  exact ⟨_, ⟨A, hA, d, hd, halg, rfl⟩, rfl⟩

end RealCase
end AmplitudeNorm.AlgebraicScalarClosure
