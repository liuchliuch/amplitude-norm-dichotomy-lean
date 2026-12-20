import AmplitudeNorm.ProjectiveWords
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.FieldSimp

/-! Exact inverse-coordinate updates. Inverses are classical arithmetic steps
only; forward physical words still contain only the supplied positive letters. -/
namespace AmplitudeNorm.ProjectiveInverse
open scoped MatrixGroups
open ProjectiveWords
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

theorem inverse_chart (A : GL (Option ι) K) (y : ι → K)
    (hd : denominator (A : Matrix (Option ι) (Option ι) K) y ≠ 0) :
    (A⁻¹ : GL (Option ι) K).val.mulVec
      (chart (action (A : Matrix (Option ι) (Option ι) K) y)) =
        (denominator (A : Matrix (Option ι) (Option ι) K) y)⁻¹ • chart y := by
  have h := congrArg (fun v => (A⁻¹ : GL (Option ι) K).val.mulVec v) (mulVec_chart A.val y hd)
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec, Matrix.mulVec_smul] at h
  have hh := congrArg (fun v => (denominator A.val y)⁻¹ • v) h
  simpa [smul_smul, hd] using hh.symm

theorem inverse_action (A : GL (Option ι) K) (y : ι → K)
    (hd : denominator A.val y ≠ 0) :
    denominator (A⁻¹).val (action A.val y) ≠ 0 ∧
      action (A⁻¹).val (action A.val y) = y := by
  have he := inverse_chart A y hd
  have hn : denominator (A⁻¹).val (action A.val y) = (denominator A.val y)⁻¹ := by
    simpa [denominator, chart] using congrFun he none
  refine ⟨by rw [hn]; exact inv_ne_zero hd, ?_⟩
  funext i
  have ht := congrFun he (some i)
  simp only [Pi.smul_apply, chart, smul_eq_mul] at ht
  simp only [action, ht, hn]
  field_simp

/-- A geometrically certified preimage makes the exact matrix-inverse update
safe and keeps it in the small domain. No inverse-choice oracle is used. -/
theorem inverse_update_mem (A : GL (Option ι) K) {B : Set (ι → K)}
    (hden : ∀ y ∈ B, denominator A.val y ≠ 0) {z : ι → K}
    (hpre : ∃ y ∈ B, action A.val y = z) :
    denominator (A⁻¹).val z ≠ 0 ∧ action (A⁻¹).val z ∈ B ∧
      action A.val (action (A⁻¹).val z) = z := by
  obtain ⟨y, hy, rfl⟩ := hpre
  obtain ⟨hn, he⟩ := inverse_action A y (hden y hy)
  exact ⟨hn, by rw [he]; exact hy, by rw [he]⟩

end AmplitudeNorm.ProjectiveInverse
