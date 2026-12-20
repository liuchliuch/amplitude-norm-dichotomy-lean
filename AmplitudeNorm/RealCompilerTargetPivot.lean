import AmplitudeNorm.RealCompilerTargetChart
import AmplitudeNorm.CompilerTargetPivot
import AmplitudeNorm.ProjectiveConjugationDensity

noncomputable section
namespace AmplitudeNorm.RealCompilerTargetPivot
open scoped MatrixGroups
 def pivot {n : ℕ} (j : Option (Fin n)) : GL (Option (Fin n)) ℝ where
  val := (Equiv.swap none j).permMatrix ℝ
  inv := (Equiv.swap none j).permMatrix ℝ
  val_inv := by rw [← Matrix.permMatrix_mul]; simp
  inv_val := by rw [← Matrix.permMatrix_mul]; simp

 theorem pivot_mulVec {n : ℕ} (j : Option (Fin n)) (v : Option (Fin n) → ℝ) :
    (pivot j).val.mulVec v = v ∘ Equiv.swap none j := Matrix.permMatrix_mulVec _

 theorem pivot_basis {n : ℕ} (j : Option (Fin n)) :
    (pivot j).val.mulVec (Pi.single none 1) = Pi.single j 1 := by
  rw [pivot_mulVec]
  funext i
  simp [Pi.single_apply, Equiv.swap_apply_eq_iff]

 theorem pivot_norm {n : ℕ} (j : Option (Fin n)) (v : Option (Fin n) → ℝ) :
    ‖(WithLp.toLp 2 ((pivot j).val.mulVec v) : EuclideanSpace ℝ (Option (Fin n)))‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Option (Fin n)))‖ := by
  rw [pivot_mulVec]
  have hs : ‖(WithLp.toLp 2 (v ∘ Equiv.swap none j) : EuclideanSpace ℝ (Option (Fin n)))‖ ^ 2 =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Option (Fin n)))‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Function.comp_apply]
    exact Equiv.sum_comp (Equiv.swap none j) (fun i => ‖v i‖ ^ 2)
  nlinarith [norm_nonneg (WithLp.toLp 2 (v ∘ Equiv.swap none j) : EuclideanSpace ℝ (Option (Fin n))),
    norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℝ (Option (Fin n)))]

 theorem exists_target_pivot {n : ℕ} (ψ : Option (Fin n) → ℝ)
    (hu : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℝ (Option (Fin n)))‖ = 1) :
    ∃ j, ((pivot j).val.mulVec ψ) none ≠ 0 := by
  have hn : ∃ j, ψ j ≠ 0 := by
    by_contra h
    push Not at h
    have hz : ψ = 0 := funext h
    simp [hz] at hu
  obtain ⟨j, hj⟩ := hn
  exact ⟨j, by simpa [pivot_mulVec] using hj⟩

 theorem pivot_algebraic {n : ℕ} (j : Option (Fin n)) (ψ : Option (Fin n) → ℝ)
    (hψ : ∀ i, IsAlgebraic ℚ (ψ i)) : ∀ i, IsAlgebraic ℚ ((pivot j).val.mulVec ψ i) := by
  rw [pivot_mulVec]
  exact fun i => hψ _

theorem conjugate_entry {n : ℕ} (j : Option (Fin n))
    (A : GL (Option (Fin n)) ℝ) (r s : Option (Fin n)) :
    ((pivot j)⁻¹ * A * pivot j).val r s =
      A.val (Equiv.swap none j r) (Equiv.swap none j s) := by
  change (((Equiv.swap none j).permMatrix ℝ * A.val) *
    (Equiv.swap none j).permMatrix ℝ) r s = _
  have hr := congrFun (Matrix.vecMul_permMatrix (R := ℝ) (Equiv.swap none j)
    (v := fun q => ((Equiv.swap none j).permMatrix ℝ * A.val) r q)) s
  have hc := congrFun (Matrix.permMatrix_mulVec (R := ℝ) (Equiv.swap none j)
    (v := fun q => A.val q (Equiv.swap none j s))) r
  exact hr.trans hc

theorem pivot_error {n : ℕ} (j : Option (Fin n)) (v ψ : Option (Fin n) → ℝ) :
    ‖(WithLp.toLp 2 ((pivot j).val.mulVec v) : EuclideanSpace ℝ (Option (Fin n))) -
      WithLp.toLp 2 ψ‖ =
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Option (Fin n))) -
      WithLp.toLp 2 ((pivot j).val.mulVec ψ)‖ := by
  have htw : (pivot j).val.mulVec ((pivot j).val.mulVec ψ) = ψ := by
    simp only [pivot_mulVec]
    funext i
    simp
  have h := pivot_norm j (v - (pivot j).val.mulVec ψ)
  rw [Matrix.mulVec_sub, htw] at h
  simpa only [WithLp.toLp_sub] using h

end AmplitudeNorm.RealCompilerTargetPivot
