import AmplitudeNorm.ProjectiveWords

/-! Word-specific denominator safety, without requiring inverse maps to preserve
a common ball. Only the letters actually selected by the compiler need be safe. -/
namespace AmplitudeNorm.ProjectiveWordSafety
open ProjectiveWords ContractingWords
variable {ι α K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

def Safe (A : α → Matrix (Option ι) (Option ι) K) : List α → (ι → K) → Prop
  | [], _ => True
  | i :: w, x => Safe A w x ∧ denominator (A i) (word (fun j => action (A j)) w x) ≠ 0

theorem safe_word_chart (A : α → Matrix (Option ι) (Option ι) K) (w : List α)
    (x : ι → K) (h : Safe A w x) :
    scalarProduct (fun i => action (A i)) (fun i => denominator (A i)) w x ≠ 0 ∧
      (matrixWord A w).mulVec (chart x) =
        scalarProduct (fun i => action (A i)) (fun i => denominator (A i)) w x •
          chart (word (fun i => action (A i)) w x) := by
  induction w with
  | nil => simp [scalarProduct, matrixWord, word]
  | cons i w ih =>
    obtain ⟨hn, he⟩ := ih h.1
    refine ⟨mul_ne_zero h.2 hn, ?_⟩
    rw [matrixWord, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, mulVec_chart _ _ h.2]
    simp only [scalarProduct, word, smul_smul]
    rw [mul_comm]

theorem safe_word_ratio (A : α → Matrix (Option ι) (Option ι) K) (w : List α)
    (x : ι → K) (h : Safe A w x) (i : ι) :
    word (fun j => action (A j)) w x i =
      (matrixWord A w).mulVec (chart x) (some i) /
        (matrixWord A w).mulVec (chart x) none := by
  obtain ⟨hn, he⟩ := safe_word_chart A w x h
  rw [he]
  simp [chart, hn]

end AmplitudeNorm.ProjectiveWordSafety
