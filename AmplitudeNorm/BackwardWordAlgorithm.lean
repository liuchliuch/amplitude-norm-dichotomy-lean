import AmplitudeNorm.ProjectiveInverse
import AmplitudeNorm.DataFieldDistanceIntervals

/-! Backward state updates use exact arithmetic in the shared number field.
The selected letters are output as positive words, rightmost letter first.
Fixed algebraic data are hardwired; this module does not assert a time bound. -/
namespace AmplitudeNorm.BackwardWordAlgorithm
open scoped MatrixGroups
open ProjectiveWords
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev State (F : AlgebraicDataField) := ι → F.fixedField

def realize (F : AlgebraicDataField) (x : State (ι := ι) F) : ι → ℂ := fun i => x i
noncomputable def tail (F : AlgebraicDataField) (x : State (ι := ι) F) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (realize F x)

noncomputable def complexMatrix (F : AlgebraicDataField)
    (A : GL (Option ι) F.fixedField) : GL (Option ι) ℂ :=
  Matrix.GeneralLinearGroup.map F.fixedField.subtype A

theorem denominator_realize (F : AlgebraicDataField)
    (A : GL (Option ι) F.fixedField) (x : State (ι := ι) F) :
    denominator (complexMatrix F A).val (realize F x) =
      ((denominator A.val x : F.fixedField) : ℂ) := by
  simp [denominator, Matrix.mulVec, dotProduct, complexMatrix,
    Matrix.GeneralLinearGroup.map, realize, chart, Fintype.sum_option]; rfl

theorem action_realize (F : AlgebraicDataField)
    (A : GL (Option ι) F.fixedField) (x : State (ι := ι) F) :
    action (complexMatrix F A).val (realize F x) = realize F (action A.val x) := by
  funext i
  simp [action, denominator, Matrix.mulVec, dotProduct, complexMatrix,
    Matrix.GeneralLinearGroup.map, realize, chart, Fintype.sum_option]; rfl

def backwardRun {X α : Type*} (choose : X → α) (back : α → X → X) : ℕ → X → List α × X
  | 0, z => ([], z)
  | k + 1, z =>
    let i := choose z
    let result := backwardRun choose back k (back i z)
    (i :: result.1, result.2)

/-- Structural invariant of the executable recursion, independent of how
rational center certificates are represented. -/
theorem backwardRun_correct {X α : Type*} (choose : X → α) (back g : α → X → X)
    (B : Set X)
    (hsafe : ∀ z ∈ B, back (choose z) z ∈ B ∧ g (choose z) (back (choose z) z) = z)
    (k : ℕ) {z : X} (hz : z ∈ B) :
    (backwardRun choose back k z).1.length = k ∧
      (backwardRun choose back k z).2 ∈ B ∧
      ContractingWords.word g (backwardRun choose back k z).1
        (backwardRun choose back k z).2 = z := by
  induction k generalizing z with
  | zero => exact ⟨rfl, hz, rfl⟩
  | succ k ih =>
    obtain ⟨hm, he⟩ := hsafe z hz
    obtain ⟨hl, hb, hw⟩ := ih hm
    exact ⟨by simpa [backwardRun] using congrArg Nat.succ hl,
      hb, by simpa [backwardRun, ContractingWords.word, hw] using he⟩

noncomputable def centers {t : ℕ} (F : AlgebraicDataField)
    (A : Fin t → GL (Option ι) F.fixedField) (i : Fin t) : State (ι := ι) F :=
  action (A i).val 0

noncomputable def chooseLetter {t : ℕ} [NeZero t] (F : AlgebraicDataField)
    (A : Fin t → GL (Option ι) F.fixedField) (R : ℚ) (hR : 0 < R)
    (x : State (ι := ι) F) : Fin t :=
  (DataFieldDistanceIntervals.selectCenter F (centers F A) x ((R / 16)^2)
    (R^2 / 1024) (by positivity)).getD 0

/-- The rational scan returns a geometrically eligible actual letter. -/
theorem chooseLetter_close {t : ℕ} [NeZero t] (F : AlgebraicDataField)
    (A : Fin t → GL (Option ι) F.fixedField) (R : ℚ) (hR : 0 < R)
    (x : State (ι := ι) F)
    (hnet : ∃ i, ‖tail F x - tail F (centers F A i)‖ < 3 * (R : ℝ) / 64) :
    ‖tail F x - tail F (centers F A (chooseLetter F A R hR x))‖ ≤ (R : ℝ) / 16 := by
  obtain ⟨i, hi, he⟩ := DataFieldDistanceIntervals.selectCenter_geometric F (centers F A) x R hR hnet
  have hc : chooseLetter F A R hR x = i := by simp [chooseLetter, hi]
  rw [hc]
  exact he

/-- Safe exact field update, derived from rational selection plus the proved
geometric preimage condition. The update itself is matrix inversion and field division. -/
theorem chosen_inverse_safe {t : ℕ} [NeZero t] (F : AlgebraicDataField)
    (A : Fin t → GL (Option ι) F.fixedField) (R : ℚ) (hR : 0 < R)
    (hden : ∀ i y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ ι)‖ ≤ (R : ℝ) →
      denominator (complexMatrix F (A i)).val y ≠ 0)
    (hpre : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ ι) - tail F (centers F A i)‖ ≤ (R : ℝ) / 16 →
      ∃ y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ ι)‖ ≤ (R : ℝ) ∧
        action (complexMatrix F (A i)).val y = z)
    (x : State (ι := ι) F)
    (hnet : ∃ i, ‖tail F x - tail F (centers F A i)‖ < 3 * (R : ℝ) / 64) :
    let i := chooseLetter F A R hR x
    let y := action (A i)⁻¹.val x
    ‖tail F y‖ ≤ (R : ℝ) ∧ action (A i).val y = x := by
  let i := chooseLetter F A R hR x
  have hc := chooseLetter_close F A R hR x hnet
  obtain ⟨_, hy, he⟩ := ProjectiveInverse.inverse_update_mem (complexMatrix F (A i))
    (B := {y | ‖(WithLp.toLp 2 y : EuclideanSpace ℂ ι)‖ ≤ (R : ℝ)})
    (hden i) (hpre i (realize F x) hc)
  have hm : complexMatrix F ((A i)⁻¹) = (complexMatrix F (A i))⁻¹ := by
    exact map_inv (Matrix.GeneralLinearGroup.map F.fixedField.subtype) (A i)
  rw [← hm, action_realize] at hy he
  rw [action_realize] at he
  refine ⟨hy, ?_⟩
  funext j
  apply Subtype.ext
  exact congrFun he j

noncomputable def compiledRun {t : ℕ} [NeZero t] (F : AlgebraicDataField)
    (A : Fin t → GL (Option ι) F.fixedField) (R : ℚ) (hR : 0 < R)
    (k : ℕ) (x : State (ι := ι) F) : List (Fin t) × State (ι := ι) F :=
  backwardRun (chooseLetter F A R hR) (fun i => action (A i)⁻¹.val) k x

noncomputable def euclideanAction (F : AlgebraicDataField)
    (A : GL (Option ι) F.fixedField) (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (action (complexMatrix F A).val x.ofLp)

theorem tail_action (F : AlgebraicDataField) (A : GL (Option ι) F.fixedField)
    (x : State (ι := ι) F) : tail F (action A.val x) = euclideanAction F A (tail F x) := by
  unfold tail euclideanAction
  rw [action_realize]

theorem tail_word {t : ℕ} (F : AlgebraicDataField) (A : Fin t → GL (Option ι) F.fixedField)
    (w : List (Fin t)) (x : State (ι := ι) F) :
    tail F (ContractingWords.word (fun i => action (A i).val) w x) =
      ContractingWords.word (fun i => euclideanAction F (A i)) w (tail F x) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [ContractingWords.word, tail_action, ih]

/-- Correctness of all n exact backward updates driven by rational selection. -/
theorem compiledRun_correct {t : ℕ} [NeZero t] (F : AlgebraicDataField)
    (A : Fin t → GL (Option ι) F.fixedField) (R : ℚ) (hR : 0 < R)
    (hden : ∀ i y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ ι)‖ ≤ (R : ℝ) →
      denominator (complexMatrix F (A i)).val y ≠ 0)
    (hpre : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ ι) - tail F (centers F A i)‖ ≤ (R : ℝ) / 16 →
      ∃ y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ ι)‖ ≤ (R : ℝ) ∧
        action (complexMatrix F (A i)).val y = z)
    (hnet : ∀ x : State (ι := ι) F, ‖tail F x‖ ≤ (R : ℝ) →
      ∃ i, ‖tail F x - tail F (centers F A i)‖ < 3 * (R : ℝ) / 64)
    (k : ℕ) (x : State (ι := ι) F) (hx : ‖tail F x‖ ≤ (R : ℝ)) :
    (compiledRun F A R hR k x).1.length = k ∧
      ‖tail F (compiledRun F A R hR k x).2‖ ≤ (R : ℝ) ∧
      ContractingWords.word (fun i => action (A i).val) (compiledRun F A R hR k x).1
        (compiledRun F A R hR k x).2 = x := by
  exact backwardRun_correct (chooseLetter F A R hR) (fun i => action (A i)⁻¹.val)
    (fun i => action (A i).val) {z | ‖tail F z‖ ≤ (R : ℝ)}
    (fun z hz => chosen_inverse_safe F A R hR hden hpre z (hnet z hz)) k hx

theorem compiledRun_error {t : ℕ} [NeZero t] (F : AlgebraicDataField)
    (A : Fin t → GL (Option ι) F.fixedField) (R : ℚ) (hR : 0 < R)
    (hden : ∀ i y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ ι)‖ ≤ (R : ℝ) →
      denominator (complexMatrix F (A i)).val y ≠ 0)
    (hpre : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ ι) - tail F (centers F A i)‖ ≤ (R : ℝ) / 16 →
      ∃ y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ ι)‖ ≤ (R : ℝ) ∧
        action (complexMatrix F (A i)).val y = z)
    (hnet : ∀ x : State (ι := ι) F, ‖tail F x‖ ≤ (R : ℝ) →
      ∃ i, ‖tail F x - tail F (centers F A i)‖ < 3 * (R : ℝ) / 64)
    (hinv : ∀ i z, ‖z‖ ≤ 3 * (R : ℝ) → ‖euclideanAction F (A i) z‖ ≤ 3 * (R : ℝ))
    (hlip : ∀ i z, ‖z‖ ≤ 3 * (R : ℝ) → ∀ u, ‖u‖ ≤ 3 * (R : ℝ) →
      ‖euclideanAction F (A i) z - euclideanAction F (A i) u‖ ≤ (1 / 3 : ℝ) * ‖z - u‖)
    (k : ℕ) (x : State (ι := ι) F) (hx : ‖tail F x‖ ≤ (R : ℝ)) :
    (compiledRun F A R hR k x).1.length = k ∧
      ‖ContractingWords.word (fun i => euclideanAction F (A i))
        (compiledRun F A R hR k x).1 0 - tail F x‖ ≤ (R : ℝ) * (1 / 3 : ℝ)^k := by
  obtain ⟨hw, hy, he⟩ := compiledRun_correct F A R hR hden hpre hnet k x hx
  refine ⟨hw, ?_⟩
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hre := congrArg (tail F) he
  rw [tail_word] at hre
  rw [← hre]
  have hzero : (0 : EuclideanSpace ℂ ι) ∈ {z | ‖z‖ ≤ 3 * (R : ℝ)} := by simp; positivity
  have hy' : tail F (compiledRun F A R hR k x).2 ∈ {z | ‖z‖ ≤ 3 * (R : ℝ)} := by
    dsimp; linarith
  have hc := ContractingWords.word_contracts
    (B' := {z : EuclideanSpace ℂ ι | ‖z‖ ≤ 3 * (R : ℝ)}) hinv hlip
    (compiledRun F A R hR k x).1 hzero hy'
  simp only [zero_sub, norm_neg, hw] at hc
  have hm := mul_le_mul_of_nonneg_left hy (show 0 ≤ (1 / 3 : ℝ)^k by positivity)
  calc
    _ ≤ (1 / 3 : ℝ)^k * ‖tail F (compiledRun F A R hR k x).2‖ := hc
    _ ≤ (1 / 3 : ℝ)^k * (R : ℝ) := hm
    _ = _ := mul_comm _ _

end AmplitudeNorm.BackwardWordAlgorithm
