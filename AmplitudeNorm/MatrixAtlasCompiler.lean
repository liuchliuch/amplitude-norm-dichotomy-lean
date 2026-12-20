import AmplitudeNorm.AlgebraicScalarClosure
import AmplitudeNorm.ContractingCompilerMachine

/-! Coordinate identities and finite algebraic matrix atlas selection from the
paper's projective SL closure premise. No compiler/atlas certificate is assumed. -/
noncomputable section
namespace AmplitudeNorm.MatrixAtlasCompiler
open scoped MatrixGroups
open ProjectiveAtlasClosure
variable {n : ℕ}

 theorem block_denominator (M : Matrix (Option (Fin n)) (Option (Fin n)) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    ComplexProjectivePerturbation.denominator (matrixBlocks M).1 (matrixBlocks M).2.1 z =
      ProjectiveWords.denominator M z.ofLp := by
  simp [ComplexProjectivePerturbation.denominator, matrixBlocks, rowLinear,
    ProjectiveWords.denominator, ProjectiveWords.chart, Matrix.mulVec, dotProduct, Fintype.sum_option]

 theorem block_action (M : Matrix (Option (Fin n)) (Option (Fin n)) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    FiniteContractingAtlas.map (matrixBlocks M) z =
      WithLp.toLp 2 (ProjectiveWords.action M z.ofLp) := by
  ext i
  simp [FiniteContractingAtlas.map, ComplexProjectivePerturbation.action,
    ComplexProjectivePerturbation.denominator, matrixBlocks, rowLinear,
    ProjectiveWords.action, ProjectiveWords.denominator, ProjectiveWords.chart,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_option, div_eq_mul_inv, mul_comm]
  ring

/-- The selected matrices are scalar normalizations of members of the original
family, and every selected entry is algebraic. The real case uses its separate
real closure theorem; this statement supplies the complex physical branch. -/
theorem finite_matrix_atlas
    (S : Set (GL (Option (Fin n)) ℂ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin n)) ℂ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (R : ℝ) (hR : 0 < R) :
    ∃ t : ℕ, ∃ A : Fin t → GL (Option (Fin n)) ℂ, ∃ _fallback : Fin t,
      (∀ i, ∃ B ∈ S, ∃ c : ℂ, c ≠ 0 ∧ IsAlgebraic ℚ c ∧ c • B.val = (A i).val) ∧
      (∀ i j k, IsAlgebraic ℚ ((A i).val j k)) ∧
      (∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ ≤ R → ∃ i,
        ‖z - WithLp.toLp 2 (ProjectiveWords.action (A i).val 0)‖ < 3 * R / 64) ∧
      (∀ i, ∀ z : Fin n → ℂ, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin n)) -
          WithLp.toLp 2 (ProjectiveWords.action (A i).val 0)‖ ≤ R / 16 →
        ∃ y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ ≤ R ∧ ProjectiveWords.action (A i).val y = z) ∧
      (∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin n))‖ ≤ 3 * R →
        ProjectiveWords.denominator (A i).val z ≠ 0) ∧
      (∀ i, ∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ ≤ 3 * R →
        ‖WithLp.toLp 2 (ProjectiveWords.action (A i).val z.ofLp)‖ ≤ 3 * R) ∧
      (∀ i, ∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ ≤ 3 * R → ∀ u, ‖u‖ ≤ 3 * R →
        ‖(WithLp.toLp 2 (ProjectiveWords.action (A i).val z.ofLp) : EuclideanSpace ℂ (Fin n)) -
          WithLp.toLp 2 (ProjectiveWords.action (A i).val u.ofLp)‖ ≤ (1 / 3 : ℝ) * ‖z - u‖) := by
  classical
  let T := {M : Matrix (Option (Fin n)) (Option (Fin n)) ℂ |
    ∃ B ∈ S, ∃ c : ℂ, c ≠ 0 ∧ IsAlgebraic ℚ c ∧ c • B.val = M}
  let P : T → FiniteContractingAtlas.Blocks ℂ (EuclideanSpace ℂ (Fin n)) := fun M => matrixBlocks M.val
  have hc (a : EuclideanSpace ℂ (Fin n)) :
      FiniteContractingAtlas.ideal (K := ℂ) a ∈ closure (Set.range P) := by
    have he : Set.range P = matrixBlocks '' T := by
      ext b; constructor
      · rintro ⟨M, rfl⟩; exact ⟨M.val, M.property, rfl⟩
      · rintro ⟨M, hM, rfl⟩; exact ⟨⟨M, hM⟩, rfl⟩
    rw [he]
    exact AlgebraicScalarClosure.ideal_algebraic_block_closure S hdense a
  obtain ⟨s, p, hnet, hpre, hden, hinv, hlip⟩ :=
    FiniteContractingAtlas.finite_actual_center_atlas_strict P R hR (fun a _ => hc a)
  have hdet (i : s) : (p i).val.det ≠ 0 := by
    obtain ⟨B, _, c, hcn, _, he⟩ := (p i).property
    rw [← he, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hcn) (Matrix.GeneralLinearGroup.det_ne_zero B)
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let A : Fin (Fintype.card s) → GL (Option (Fin n)) ℂ :=
    fun i => Matrix.GeneralLinearGroup.mkOfDetNeZero (p (e i)).val (hdet (e i))
  obtain ⟨i0, _⟩ := hnet 0 (by simpa using hR.le)
  refine ⟨Fintype.card s, A, e.symm i0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact (p (e i)).property
  · intro i j k
    obtain ⟨B, hB, c, _, hc, he⟩ := (p (e i)).property
    change IsAlgebraic ℚ ((p (e i)).val j k)
    rw [← he]
    exact hc.mul (halg B hB j k)
  · intro z hz
    obtain ⟨i, hi⟩ := hnet z hz
    refine ⟨e.symm i, ?_⟩
    simpa [A, P, block_action] using hi
  · intro i z hz
    obtain ⟨y, hy, he⟩ := hpre (e i) (WithLp.toLp 2 z)
      (by simpa [A, P, block_action] using hz)
    refine ⟨y.ofLp, hy, ?_⟩
    have he' := congrArg (fun v : EuclideanSpace ℂ (Fin n) => v.ofLp) he
    simpa [A, P, block_action] using he'
  · intro i z hz
    simpa [A, P, block_denominator] using hden (e i) (WithLp.toLp 2 z) hz
  · intro i z hz
    simpa [A, P, block_action] using hinv (e i) z hz
  · intro i z hz u hu
    simpa [A, P, block_action] using hlip (e i) z hz u hu

end AmplitudeNorm.MatrixAtlasCompiler
