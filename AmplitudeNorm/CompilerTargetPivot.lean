import AmplitudeNorm.CompilerTargetChart
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Choosing a nonzero computational chart coordinate for each fixed target.
The permutation changes mathematical coordinates only; it is not a physical gate. -/
noncomputable section
namespace AmplitudeNorm.CompilerTargetPivot
open scoped MatrixGroups

 def pivot {n : ℕ} (j : Option (Fin n)) : GL (Option (Fin n)) ℂ where
  val := (Equiv.swap none j).permMatrix ℂ
  inv := (Equiv.swap none j).permMatrix ℂ
  val_inv := by rw [← Matrix.permMatrix_mul]; simp
  inv_val := by rw [← Matrix.permMatrix_mul]; simp

 theorem pivot_mulVec {n : ℕ} (j : Option (Fin n)) (v : Option (Fin n) → ℂ) :
    (pivot j).val.mulVec v = v ∘ Equiv.swap none j := Matrix.permMatrix_mulVec _

 theorem pivot_basis {n : ℕ} (j : Option (Fin n)) :
    (pivot j).val.mulVec (Pi.single none 1) = Pi.single j 1 := by
  rw [pivot_mulVec]
  funext i
  simp [Pi.single_apply, Equiv.swap_apply_eq_iff]

 theorem pivot_norm {n : ℕ} (j : Option (Fin n)) (v : Option (Fin n) → ℂ) :
    ‖(WithLp.toLp 2 ((pivot j).val.mulVec v) : EuclideanSpace ℂ (Option (Fin n)))‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Option (Fin n)))‖ := by
  rw [pivot_mulVec]
  have hs : ‖(WithLp.toLp 2 (v ∘ Equiv.swap none j) : EuclideanSpace ℂ (Option (Fin n)))‖ ^ 2 =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Option (Fin n)))‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Function.comp_apply]
    exact Equiv.sum_comp (Equiv.swap none j) (fun i => ‖v i‖ ^ 2)
  nlinarith [norm_nonneg (WithLp.toLp 2 (v ∘ Equiv.swap none j) : EuclideanSpace ℂ (Option (Fin n))),
    norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℂ (Option (Fin n)))]

 theorem exists_target_pivot {n : ℕ} (ψ : Option (Fin n) → ℂ)
    (hu : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Option (Fin n)))‖ = 1) :
    ∃ j, ((pivot j).val.mulVec ψ) none ≠ 0 := by
  have hn : ∃ j, ψ j ≠ 0 := by
    by_contra h
    push Not at h
    have hz : ψ = 0 := funext h
    simp [hz] at hu
  obtain ⟨j, hj⟩ := hn
  exact ⟨j, by simpa [pivot_mulVec] using hj⟩

 theorem pivot_algebraic {n : ℕ} (j : Option (Fin n)) (ψ : Option (Fin n) → ℂ)
    (hψ : ∀ i, IsAlgebraic ℚ (ψ i)) : ∀ i, IsAlgebraic ℚ ((pivot j).val.mulVec ψ i) := by
  rw [pivot_mulVec]
  exact fun i => hψ _

 theorem pivot_initialization {k n : ℕ}
    (embed : Matrix (Bits k) (Option (Fin n)) ℂ) (j : Option (Fin n))
    (x : Bits k) (phase : ℂ)
    (hinit : embed.mulVec (Pi.single j 1) = phase • Pi.single x 1) :
    (embed * (pivot j).val).mulVec (Pi.single none 1) = phase • Pi.single x 1 := by
  rw [← Matrix.mulVec_mulVec, pivot_basis, hinit]

theorem conjugate_entry {n : ℕ} (j : Option (Fin n))
    (A : GL (Option (Fin n)) ℂ) (r s : Option (Fin n)) :
    ((pivot j)⁻¹ * A * pivot j).val r s =
      A.val (Equiv.swap none j r) (Equiv.swap none j s) := by
  change (((Equiv.swap none j).permMatrix ℂ * A.val) *
    (Equiv.swap none j).permMatrix ℂ) r s = _
  have hr := congrFun (Matrix.vecMul_permMatrix (R := ℂ) (Equiv.swap none j)
    (v := fun q => ((Equiv.swap none j).permMatrix ℂ * A.val) r q)) s
  have hc := congrFun (Matrix.permMatrix_mulVec (R := ℂ) (Equiv.swap none j)
    (v := fun q => A.val q (Equiv.swap none j s))) r
  exact hr.trans hc

 theorem conjugate_sector {G : Library} {k n : ℕ}
    (embed : Matrix (Bits k) (Option (Fin n)) ℂ)
    (P A : GL (Option (Fin n)) ℂ) (T : Gadget G k k) (ν : ℂ)
    (h : T.matrix * embed = ν • (embed * A.val)) :
    T.matrix * (embed * P.val) =
      ν • ((embed * P.val) * (P⁻¹ * A * P).val) := by
  have hPP : P.val * P⁻¹.val = 1 := P.val_inv
  change T.matrix * (embed * P.val) = ν • ((embed * P.val) * ((P⁻¹.val * A.val) * P.val))
  rw [← Matrix.mul_assoc T.matrix, h, Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P.val P⁻¹.val, hPP, Matrix.one_mul]

theorem pivot_error {n : ℕ} (j : Option (Fin n)) (v ψ : Option (Fin n) → ℂ) :
    ‖(WithLp.toLp 2 ((pivot j).val.mulVec v) : EuclideanSpace ℂ (Option (Fin n))) -
      WithLp.toLp 2 ψ‖ =
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Option (Fin n))) -
      WithLp.toLp 2 ((pivot j).val.mulVec ψ)‖ := by
  have htw : (pivot j).val.mulVec ((pivot j).val.mulVec ψ) = ψ := by
    simp only [pivot_mulVec]
    funext i
    simp
  have h := pivot_norm j (v - (pivot j).val.mulVec ψ)
  rw [Matrix.mulVec_sub, htw] at h
  simpa only [WithLp.toLp_sub] using h

end AmplitudeNorm.CompilerTargetPivot
