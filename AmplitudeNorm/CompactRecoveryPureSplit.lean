import AmplitudeNorm.CompactRecoveryUnaryBase

/-! A rank-one actual marginal forces a literal product split. The factors
are computational slices of the original state, with explicit pivot scalar;
no arbitrary tensor-factor availability hypothesis is introduced. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer CompactUnary CircuitTensor
open scoped ComplexOrder

/-- Rank one gives a concrete pivot factorization of every entry. -/
theorem rank_one_pivot {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (hr : A.rank = 1) (i₀ : ι) (j₀ : κ) (hp : A i₀ j₀ ≠ 0) :
    ∀ i j, A i j = A i j₀ * (A i₀ j / A i₀ j₀) := by
  classical
  let W := LinearMap.range A.mulVecLin
  have hm (j : κ) : (fun i => A i j) ∈ W := by
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  let v : W := ⟨fun i => A i j₀, hm j₀⟩
  have hv : v ≠ 0 := by
    intro h
    have he := congrArg (fun w : W => w.val i₀) h
    exact hp he
  have hd : Module.finrank ℂ W = 1 := hr
  intro i j
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hd hv (⟨fun i => A i j, hm j⟩ : W)
  have hci := congrArg (fun w : W => w.val i) hc
  have hc0 := congrArg (fun w : W => w.val i₀) hc
  change c * A i j₀ = A i j at hci
  change c * A i₀ j₀ = A i₀ j at hc0
  rw [← hci, ← hc0, mul_div_cancel_right₀ _ hp]
  exact mul_comm _ _

/-- The factors are the original pivot column and pivot row, not arbitrary
chosen vectors. Thus both are recoverable by computational postselection. -/
theorem pure_marginal_pivot {n : ℕ} (s : Bits (n+1) → ℂ)
    (hr : (marginalMatrix s).rank = 1) :
    ∃ b₀ : Bits 1, ∃ x₀ : Bits n, s (join x₀ b₀) ≠ 0 ∧
      ∀ x b, s (join x b) = s (join x₀ b) * (s (join x b₀) / s (join x₀ b₀)) := by
  have hrA : (marginalFlatten s).rank = 1 := by
    rw [marginalMatrix_eq_gram, Matrix.rank_self_mul_conjTranspose] at hr
    exact hr
  have hA : marginalFlatten s ≠ 0 := by
    intro h
    rw [h, Matrix.rank_zero] at hrA
    norm_num at hrA
  have hex : ∃ b x, marginalFlatten s b x ≠ 0 := by
    by_contra! h
    apply hA
    ext b x
    exact h b x
  obtain ⟨b₀, x₀, hp⟩ := hex
  refine ⟨b₀, x₀, hp, ?_⟩
  intro x b
  exact rank_one_pivot (marginalFlatten s) hrA b₀ x₀ hp b x

end AmplitudeNorm.CompactRecovery
