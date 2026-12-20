import AmplitudeNorm.RealCompilerField
import AmplitudeNorm.FieldContractingCompilerMachine

/-! Exact real geometry for the complex-subfield arithmetic machine. -/
namespace AmplitudeNorm.RealCompilerGeometry
open scoped MatrixGroups
open ProjectiveWords BackwardWordAlgorithm
variable (F : AlgebraicDataField) (e : F.fixedField →+* ℝ)

 theorem denominator_map {n : ℕ}
    (A : Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField) (x : Fin n → F.fixedField) :
    denominator (A.map e) (fun i => e (x i)) = e (denominator A x) := by
  simp only [denominator, Matrix.mulVec, dotProduct, Fintype.sum_option, chart,
    Matrix.map_apply, mul_one, map_add, map_sum, map_mul]

 theorem action_map {n : ℕ}
    (A : Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField) (x : Fin n → F.fixedField) :
    action (A.map e) (fun i => e (x i)) = fun i => e (action A x i) := by
  funext i
  simp only [action, denominator_map F e, map_div₀]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, chart,
    Matrix.map_apply, mul_one, map_add, map_sum, map_mul]

 theorem tail_sub_norm {n : ℕ}
    (he : ∀ x, ((e x : ℝ) : ℂ) = (x : ℂ)) (x y : Fin n → F.fixedField) :
    ‖tail F x - tail F y‖ =
      ‖(WithLp.toLp 2 (fun i => e (x i)) : EuclideanSpace ℝ (Fin n)) -
        WithLp.toLp 2 (fun i => e (y i))‖ := by
  change ‖tail F x - tail F y‖ = ‖RealCompilerField.realTail e x - RealCompilerField.realTail e y‖
  rw [← RealCompilerField.realTail_sub, RealCompilerField.realTail_norm F e he]
  congr 1

 theorem inverse_safe {n t : ℕ}
    (he : ∀ x, ((e x : ℝ) : ℂ) = (x : ℂ))
    (A : Fin t → GL (Option (Fin n)) F.fixedField) (R : ℚ)
    (hden : ∀ i y, ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ≤ (R : ℝ) →
      denominator ((A i).val.map e) y ≠ 0)
    (hpre : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) -
        WithLp.toLp 2 (action ((A i).val.map e) 0)‖ ≤ (R : ℝ) / 16 →
      ∃ y, ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ≤ (R : ℝ) ∧
        action ((A i).val.map e) y = z)
    (i : Fin t) (x : State (ι := Fin n) F)
    (hc : ‖tail F x - tail F (centers F A i)‖ ≤ (R : ℝ) / 16) :
    denominator (A i)⁻¹.val x ≠ 0 ∧
      ‖tail F (action (A i)⁻¹.val x)‖ ≤ (R : ℝ) ∧
      action (A i).val (action (A i)⁻¹.val x) = x := by
  let B := Matrix.GeneralLinearGroup.map e (A i)
  have hm : (B⁻¹).val = ((A i)⁻¹.val).map e := by
    exact congrArg Units.val (map_inv (Matrix.GeneralLinearGroup.map e) (A i)).symm
  have hc' : ‖(WithLp.toLp 2 (fun j => e (x j)) : EuclideanSpace ℝ (Fin n)) -
      WithLp.toLp 2 (action ((A i).val.map e) 0)‖ ≤ (R : ℝ) / 16 := by
    rw [tail_sub_norm F e he] at hc
    have hz : action ((A i).val.map e) 0 = fun j => e (centers F A i j) := by
      simpa only [centers, Pi.zero_apply, map_zero, Pi.zero_def] using action_map F e (A i).val 0
    rw [hz]
    exact hc
  obtain ⟨hn, hy, hrec⟩ := ProjectiveInverse.inverse_update_mem B
    (B := {y | ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ≤ (R : ℝ)})
    (hden i) (hpre i (fun j => e (x j)) hc')
  rw [hm, action_map F e] at hy hrec
  have hrec' : (fun j => e (action (A i).val (action (A i)⁻¹.val x) j)) = fun j => e (x j) := by
    rw [← action_map F e]
    exact hrec
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    apply hn
    rw [hm, denominator_map F e, hz, map_zero]
  · rw [RealCompilerField.tail_norm_eq F e he]
    exact hy
  · funext j
    exact e.injective (congrFun hrec' j)

end AmplitudeNorm.RealCompilerGeometry
