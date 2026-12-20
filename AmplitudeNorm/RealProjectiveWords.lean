import AmplitudeNorm.PhysicalCompilerWord

/-! Embedding real projective words into the complex physical Hilbert space. -/
namespace AmplitudeNorm.RealProjectiveWords
open ProjectiveWords ContractingWords

 def liftVec {ι : Type*} (x : ι → ℝ) : ι → ℂ := fun i => (x i : ℂ)

 theorem denominator_lift {n : ℕ}
    (A : Matrix (Option (Fin n)) (Option (Fin n)) ℝ) (x : Fin n → ℝ) :
    denominator (A.map Complex.ofReal) (liftVec x) = ((denominator A x : ℝ) : ℂ) := by
  simp [denominator, Matrix.mulVec, dotProduct, Fintype.sum_option, chart, liftVec]

 theorem action_lift {n : ℕ}
    (A : Matrix (Option (Fin n)) (Option (Fin n)) ℝ) (x : Fin n → ℝ) :
    action (A.map Complex.ofReal) (liftVec x) = liftVec (action A x) := by
  funext i
  simp [action, denominator_lift, Matrix.mulVec, dotProduct, Fintype.sum_option, chart, liftVec]

 theorem word_lift {n t : ℕ}
    (A : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) ℝ)
    (w : List (Fin t)) (x : Fin n → ℝ) :
    word (fun i => action ((A i).map Complex.ofReal)) w (liftVec x) =
      liftVec (word (fun i => action (A i)) w x) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [word, ih, action_lift]; rfl

 theorem word_euclidean {n t : ℕ}
    (A : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) ℝ)
    (w : List (Fin t)) (x : Fin n → ℝ) :
    word (fun i (z : EuclideanSpace ℝ (Fin n)) => WithLp.toLp 2 (action (A i) z.ofLp))
      w (WithLp.toLp 2 x) = WithLp.toLp 2 (word (fun i => action (A i)) w x) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [word, ih, WithLp.ofLp_toLp]

 theorem lifted_invariance {n t : ℕ}
    (A : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) ℝ)
    {B : Set (Fin n → ℝ)}
    (hinv : ∀ i x, x ∈ B → action (A i) x ∈ B) :
    ∀ i x, x ∈ liftVec '' B → action ((A i).map Complex.ofReal) x ∈ liftVec '' B := by
  rintro i _ ⟨x, hx, rfl⟩
  exact ⟨action (A i) x, hinv i x hx, (action_lift (A i) x).symm⟩

 theorem lifted_safety {n t : ℕ}
    (A : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) ℝ)
    {B : Set (Fin n → ℝ)}
    (hden : ∀ i x, x ∈ B → denominator (A i) x ≠ 0) :
    ∀ i x, x ∈ liftVec '' B → denominator ((A i).map Complex.ofReal) x ≠ 0 := by
  rintro i _ ⟨x, hx, rfl⟩
  rw [denominator_lift]
  exact_mod_cast hden i x hx

theorem lift_mulVec {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    (A.map Complex.ofReal).mulVec (liftVec x) = liftVec (A.mulVec x) := by
  funext i
  simp [Matrix.mulVec, dotProduct, liftVec]

theorem lift_norm {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖(WithLp.toLp 2 (liftVec x) : EuclideanSpace ℂ ι)‖ =
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.norm_sq_eq, liftVec]

 theorem lift_sub_norm {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    ‖(WithLp.toLp 2 (liftVec x) : EuclideanSpace ℂ ι) - WithLp.toLp 2 (liftVec y)‖ =
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι) - WithLp.toLp 2 y‖ := by
  have hs : liftVec (x-y) = liftVec x - liftVec y := by
    funext i
    simp [liftVec]
  have h := lift_norm (x-y)
  rw [hs, WithLp.toLp_sub, WithLp.toLp_sub] at h
  exact h

end AmplitudeNorm.RealProjectiveWords
