import AmplitudeNorm.ProjectiveClosure
import AmplitudeNorm.FiniteContractingAtlas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Determinant foundation for affine projective targets

This file establishes the actual Option-coordinate affine determinant, scalar
normalization, and continuous operator-block extraction. Projective SL closure
is lifted through the genuine open quotient to construct a finite contracting
alphabet and positive-word approximations. Algebraic normalization and effective
complexity are not asserted.
-/
namespace AmplitudeNorm.ProjectiveAtlasClosure
open scoped MatrixGroups
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Actual affine chart matrix with contraction ratio q. -/
def affineMatrix (q : K) (a : ι → K) : Matrix (Option ι) (Option ι) K
  | none, none => 1
  | none, some _ => 0
  | some i, none => a i
  | some i, some j => if i = j then q else 0

theorem affineMatrix_det (q : K) (a : ι → K) :
    (affineMatrix q a).det = q ^ Fintype.card ι := by
  let d : Option ι → K := fun i => i.elim 1 (fun _ => q)
  let c : Option ι → K := fun i => i.elim 0 a
  have he : (affineMatrix q a).det = (Matrix.diagonal d).det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const c none rfl
    intro i j
    cases i <;> cases j <;> simp [affineMatrix, Matrix.diagonal, d, c]
  rw [he, Matrix.det_diagonal]
  simp [d, Fintype.prod_option]

/-- Real normalization needs positive determinant only, not surjectivity
of SL onto all of real PGL. -/
theorem positive_det_normalization {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (M : Matrix n n ℝ) (hM : 0 < M.det) :
    ∃ c : ℝ, 0 < c ∧ (c • M).det = 1 := by
  let c := Real.rpow M.det⁻¹ ((Fintype.card n : ℝ)⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos (inv_pos.mpr hM) _
  refine ⟨c, hc, ?_⟩
  rw [Matrix.det_smul]
  have hp : c ^ Fintype.card n = M.det⁻¹ :=
    Real.rpow_inv_natCast_pow (inv_nonneg.mpr hM.le) (Fintype.card_ne_zero)
  rw [hp, inv_mul_cancel₀ (ne_of_gt hM)]

/-- In particular the paper's real affine target has an actual SL representative. -/
theorem real_affine_SL (a : ι → ℝ) :
    ∃ c : ℝ, 0 < c ∧ (c • affineMatrix (1 / 4 : ℝ) a).det = 1 := by
  apply positive_det_normalization
  rw [affineMatrix_det]
  positivity

/-- The complex affine target uses the same positive real determinant root.
No choice of a complex branch is needed for this particular target. -/
theorem complex_affine_SL (a : ι → ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ (c • affineMatrix (1 / 4 : ℂ) a).det = 1 := by
  obtain ⟨c, hc, he⟩ := real_affine_SL (0 : ι → ℝ)
  refine ⟨(c : ℂ), by exact_mod_cast (ne_of_gt hc), ?_⟩
  rw [Matrix.det_smul, affineMatrix_det] at he ⊢
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using congrArg Complex.ofReal he

section BlockCoordinates
variable {𝕜 : Type*} [RCLike 𝕜]

/-- The actual first-row functional on Euclidean tail coordinates. -/
noncomputable def rowLinear (M : Matrix (Option ι) (Option ι) 𝕜) :
    EuclideanSpace 𝕜 ι →ₗ[𝕜] 𝕜 where
  toFun z := ∑ j, M none (some j) * z j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

/-- Extraction of the actual four matrix blocks, with Euclidean operator norms. -/
noncomputable def matrixBlocks (M : Matrix (Option ι) (Option ι) 𝕜) :
    FiniteContractingAtlas.Blocks 𝕜 (EuclideanSpace 𝕜 ι) :=
  (M none none, (rowLinear M).toContinuousLinearMap,
    WithLp.toLp 2 (fun i => M (some i) none),
    (Matrix.toEuclideanLin (M.submatrix some some)).toContinuousLinearMap)

/-- Block extraction is linear, including the operator-norm coordinates. -/
noncomputable def matrixBlocksLinear : Matrix (Option ι) (Option ι) 𝕜 →ₗ[𝕜]
    FiniteContractingAtlas.Blocks 𝕜 (EuclideanSpace 𝕜 ι) where
  toFun := matrixBlocks
  map_add' M N := by
    apply Prod.ext
    · rfl
    apply Prod.ext
    · ext z; simp [matrixBlocks, rowLinear, add_mul, Finset.sum_add_distrib]
    apply Prod.ext
    · rfl
    · simp [matrixBlocks, Matrix.submatrix_add, map_add]
  map_smul' c M := by
    apply Prod.ext
    · rfl
    apply Prod.ext
    · ext z; simp [matrixBlocks, rowLinear, Finset.mul_sum, mul_assoc]
    apply Prod.ext
    · rfl
    · simp [matrixBlocks, Matrix.submatrix_smul, map_smul]

/-- Entrywise matrix convergence implies convergence of all four blocks in
operator norm. This uses finite-dimensionality, not a topology assumption. -/
theorem continuous_matrixBlocks : Continuous (matrixBlocks (ι := ι) (𝕜 := 𝕜)) :=
  (matrixBlocksLinear (ι := ι) (𝕜 := 𝕜)).continuous_of_finiteDimensional

theorem matrixBlocks_affine (a : EuclideanSpace 𝕜 ι) :
    matrixBlocks (affineMatrix (1 / 4 : 𝕜) (fun i => a i)) =
      FiniteContractingAtlas.ideal (K := 𝕜) a := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · ext z; simp [matrixBlocks, rowLinear, affineMatrix, FiniteContractingAtlas.ideal]
  apply Prod.ext
  · rfl
  · ext z i
    simp [matrixBlocks, affineMatrix, FiniteContractingAtlas.ideal,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

theorem affine_SL_scalar (a : EuclideanSpace 𝕜 ι) :
    ∃ c : 𝕜, c ≠ 0 ∧ (c • affineMatrix (1 / 4 : 𝕜) (fun i => a i)).det = 1 := by
  obtain ⟨c, hc, he⟩ := real_affine_SL (0 : ι → ℝ)
  refine ⟨(c : 𝕜), ?_, ?_⟩
  · intro hh
    have hz := congrArg RCLike.re hh
    simp only [RCLike.ofReal_re, map_zero] at hz
    exact (ne_of_gt hc) hz
  · rw [Matrix.det_smul, affineMatrix_det] at he ⊢
    simpa only [RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_div,
      RCLike.ofReal_one, RCLike.ofReal_ofNat] using congrArg (fun r : ℝ => (r : 𝕜)) he

theorem matrixBlocks_projective_closure
    (S : Set (GL (Option ι) 𝕜)) (F : GL (Option ι) 𝕜)
    (hF : Matrix.ProjGenLinGroup.mk F ∈ closure (Matrix.ProjGenLinGroup.mk '' S)) :
    matrixBlocks (F : Matrix (Option ι) (Option ι) 𝕜) ∈
      closure (matrixBlocks '' {B : Matrix (Option ι) (Option ι) 𝕜 |
        ∃ A ∈ S, ∃ c : 𝕜, c ≠ 0 ∧ c • (A : Matrix (Option ι) (Option ι) 𝕜) = B}) := by
  exact image_closure_subset_closure_image continuous_matrixBlocks
    (Set.mem_image_of_mem _ (ProjectiveClosure.matrix_closure_scalar_saturation S F hF))

/-- The original projective SL-closure hypothesis suffices for every affine
ideal target. This does not assert surjectivity of real SL onto PGL. -/
theorem ideal_block_closure_of_SL
    (S : Set (GL (Option ι) 𝕜))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option ι) 𝕜,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (a : EuclideanSpace 𝕜 ι) :
    FiniteContractingAtlas.ideal (K := 𝕜) a ∈
      closure (matrixBlocks '' {B : Matrix (Option ι) (Option ι) 𝕜 |
        ∃ A ∈ S, ∃ c : 𝕜, c ≠ 0 ∧ c • (A : Matrix (Option ι) (Option ι) 𝕜) = B}) := by
  let M := affineMatrix (1 / 4 : 𝕜) (fun i => a i)
  have hdet : M.det ≠ 0 := by
    dsimp [M]
    rw [affineMatrix_det]
    exact pow_ne_zero _ (div_ne_zero one_ne_zero (by norm_num))
  let F := Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet
  obtain ⟨c, hc, hnorm⟩ := affine_SL_scalar a
  let Q : Matrix.SpecialLinearGroup (Option ι) 𝕜 := ⟨c • M, hnorm⟩
  have heq : Matrix.ProjGenLinGroup.mk F = Q.toPGL := by
    apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
    refine ⟨Units.mk0 c hc, Units.ext ?_⟩
    ext i j
    simp [F, Q, Matrix.SpecialLinearGroup.toGL, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, mul_comm]
  have hf : Matrix.ProjGenLinGroup.mk F ∈ closure (Matrix.ProjGenLinGroup.mk '' S) :=
    heq ▸ hdense Q
  have hb := matrixBlocks_projective_closure S F hf
  change matrixBlocks M ∈ _ at hb
  rwa [matrixBlocks_affine] at hb

/-- End-to-end analytic compiler conditional on projective SL closure.
The alphabet consists of nonzero scalar normalizations of members of S.
Selection of algebraic normalization scalars and effective runtime are separate. -/
theorem finite_words_of_projective_SL
    (S : Set (GL (Option ι) 𝕜))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option ι) 𝕜,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (R : ℝ) (hR : 0 < R) :
    let T := {B : Matrix (Option ι) (Option ι) 𝕜 |
      ∃ A ∈ S, ∃ c : 𝕜, c ≠ 0 ∧ c • (A : Matrix (Option ι) (Option ι) 𝕜) = B}
    ∃ alphabet : Finset T, ∀ k : ℕ, ∀ z : EuclideanSpace 𝕜 ι, ‖z‖ ≤ R →
      ∃ w : List T, w.length = k ∧ (∀ i ∈ w, i ∈ alphabet) ∧
        (∀ v : List T, v.IsSuffix w →
          ‖ContractingWords.word (fun i => FiniteContractingAtlas.map (matrixBlocks i.val)) v 0‖ ≤ 3 * R) ∧
        ‖ContractingWords.word (fun i => FiniteContractingAtlas.map (matrixBlocks i.val)) w 0 - z‖ ≤
          R * (1 / 3 : ℝ) ^ k := by
  dsimp only
  let T := {B : Matrix (Option ι) (Option ι) 𝕜 |
    ∃ A ∈ S, ∃ c : 𝕜, c ≠ 0 ∧ c • (A : Matrix (Option ι) (Option ι) 𝕜) = B}
  apply FiniteContractingAtlas.finite_actual_words
    (fun i : T => matrixBlocks i.val) R hR
  intro a _
  have heq : Set.range (fun i : T => matrixBlocks i.val) = matrixBlocks '' T := by
    ext b
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨M, hM, rfl⟩; exact ⟨⟨M, hM⟩, rfl⟩
  rw [heq]
  exact ideal_block_closure_of_SL S hdense a

end BlockCoordinates
end AmplitudeNorm.ProjectiveAtlasClosure
