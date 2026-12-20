import AmplitudeNorm.ContractingLoopMachine
import AmplitudeNorm.BackwardWordAlgorithm
import AmplitudeNorm.ProjectiveWordSafety

/-! Reachable-state certificates for the actual TM2 loop's semantic function.
Every selected inverse denominator is proved nonzero. Inverse maps need not
preserve the ball away from the chosen backward branch. -/
noncomputable section
namespace AmplitudeNorm.ContractingLoopCorrectness
open scoped MatrixGroups
open ProjectiveWords ContractingWords BackwardWordAlgorithm ProjectiveWordSafety
variable (F : AlgebraicDataField) {n t : ℕ}

 theorem inverse_safe_of_close
    (A : Fin t → GL (Option (Fin n)) F.fixedField) (R : ℚ)
    (hden : ∀ i y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ ≤ (R : ℝ) →
      denominator (complexMatrix F (A i)).val y ≠ 0)
    (hpre : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin n)) - tail F (centers F A i)‖ ≤ (R : ℝ) / 16 →
      ∃ y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ ≤ (R : ℝ) ∧
        action (complexMatrix F (A i)).val y = z)
    (i : Fin t) (x : State (ι := Fin n) F)
    (hc : ‖tail F x - tail F (centers F A i)‖ ≤ (R : ℝ) / 16) :
    denominator (A i)⁻¹.val x ≠ 0 ∧
      ‖tail F (action (A i)⁻¹.val x)‖ ≤ (R : ℝ) ∧
      action (A i).val (action (A i)⁻¹.val x) = x := by
  obtain ⟨hn, hy, he⟩ := ProjectiveInverse.inverse_update_mem (complexMatrix F (A i))
    (B := {y | ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ ≤ (R : ℝ)})
    (hden i) (hpre i (realize F x) hc)
  have hm : complexMatrix F ((A i)⁻¹) = (complexMatrix F (A i))⁻¹ := by
    exact map_inv (Matrix.GeneralLinearGroup.map F.fixedField.subtype) (A i)
  rw [← hm, action_realize] at hy he
  rw [action_realize] at he
  refine ⟨?_, hy, ?_⟩
  · intro hz
    apply hn
    rw [← hm, denominator_realize, hz]
    rfl
  · funext j; apply Subtype.ext; exact congrFun he j

/-- The actual loop state is an admissible inverse matrix word of exactly k
letters applied to the fixed seed. This is the input to polynomial height bounds. -/
theorem loop_state_certificate
    (A : Fin t → GL (Option (Fin n)) F.fixedField) (R : ℚ) (hR : 0 < R) (fallback : Fin t)
    (hden : ∀ i y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ ≤ (R : ℝ) →
      denominator (complexMatrix F (A i)).val y ≠ 0)
    (hpre : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin n)) - tail F (centers F A i)‖ ≤ (R : ℝ) / 16 →
      ∃ y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ ≤ (R : ℝ) ∧
        action (complexMatrix F (A i)).val y = z)
    (hnet : ∀ x : State (ι := Fin n) F, ‖tail F x‖ ≤ (R : ℝ) →
      ∃ i, ‖tail F x - tail F (centers F A i)‖ < 3 * (R : ℝ) / 64)
    (seed : State (ι := Fin n) F) (hseed : ‖tail F seed‖ ≤ (R : ℝ)) (k : ℕ) :
    let out := (ContractingLoopMachine.body F (centers F A) (fun i => (A i)⁻¹.val)
      ((R / 16)^2) fallback)^[k] ([], seed)
    ∃ w : List (Fin t), w.length = k ∧ out.1 = w.map Fin.val ∧
      out.2 = word (fun i => action (A i)⁻¹.val) w seed ∧
      Safe (fun i => (A i)⁻¹.val) w seed ∧ ‖tail F out.2‖ ≤ (R : ℝ) ∧
      word (fun i => action (A i).val) w.reverse out.2 = seed := by
  induction k with
  | zero => exact ⟨[], rfl, rfl, rfl, trivial, hseed, rfl⟩
  | succ k ih =>
    obtain ⟨w, hw, ht, hs, hsafe, hb, hrec⟩ := ih
    let old := (ContractingLoopMachine.body F (centers F A) (fun i => (A i)⁻¹.val)
      ((R / 16)^2) fallback)^[k] ([], seed)
    obtain ⟨i, he, hc⟩ := ContractingStepMachine.step_geometric F (centers F A)
      (fun i => (A i)⁻¹.val) fallback old.2 R hR (hnet old.2 hb)
    have hc' : ‖tail F old.2 - tail F (centers F A i)‖ ≤ (R : ℝ) / 16 := hc
    obtain ⟨hn, hy, hforward⟩ := inverse_safe_of_close F A R hden hpre i old.2 hc'
    refine ⟨i :: w, by simp [hw], ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      change (ContractingStepMachine.step F (centers F A) (fun i => (A i)⁻¹.val)
        ((R / 16)^2) fallback (List.finRange t) old.2).1 :: old.1 = (i :: w).map Fin.val
      rw [he]
      exact congrArg (List.cons i.val) ht
    · rw [Function.iterate_succ_apply']
      change (ContractingStepMachine.step F (centers F A) (fun i => (A i)⁻¹.val)
        ((R / 16)^2) fallback (List.finRange t) old.2).2 = _
      rw [he]
      exact congrArg (action (A i)⁻¹.val) hs
    · exact ⟨hsafe, by simpa only [← hs] using hn⟩
    · rw [Function.iterate_succ_apply']
      change ‖tail F (ContractingStepMachine.step F (centers F A) (fun i => (A i)⁻¹.val)
        ((R / 16)^2) fallback (List.finRange t) old.2).2‖ ≤ (R : ℝ)
      rw [he]
      exact hy
    · rw [Function.iterate_succ_apply']
      change word (fun i => action (A i).val) (i :: w).reverse
        (ContractingStepMachine.step F (centers F A) (fun i => (A i)⁻¹.val)
          ((R / 16)^2) fallback (List.finRange t) old.2).2 = seed
      rw [he, List.reverse_cons]
      have happ (u v : List (Fin t)) (z : State (ι := Fin n) F) :
          word (fun i => action (A i).val) (u ++ v) z =
            word (fun i => action (A i).val) u (word (fun i => action (A i).val) v z) := by
        induction u with
        | nil => rfl
        | cons j u ih => simp [word, ih]
      rw [happ]
      simp only [word, hforward]
      exact hrec

end AmplitudeNorm.ContractingLoopCorrectness
