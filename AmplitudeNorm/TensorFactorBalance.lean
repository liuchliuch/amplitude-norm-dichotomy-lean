import AmplitudeNorm.PhysicalModel
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! Consequences of two-sided unitarity for existing rectangular tensor factors.
This module does not assert existence of a tensor-factor decomposition. -/
namespace AmplitudeNorm.TensorFactorBalance
open scoped Matrix Kronecker BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]

omit [Fintype ι] [Fintype κ] in
/-- A tensor identity forces both factors to be reciprocal scalar identities. -/
theorem tensor_identity (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ)
    (h : X ⊗ₖ Y = 1) :
    ∃ c : ℂ, c ≠ 0 ∧ X = c • 1 ∧ Y = c⁻¹ • 1 := by
  classical
  let i : ι := Classical.choice inferInstance
  let j : κ := Classical.choice inferInstance
  have hd : X i i * Y j j = 1 := by
    simpa using congrArg (fun M => M (i,j) (i,j)) h
  have hx : X i i ≠ 0 := by intro hz; simp [hz] at hd
  have hy : Y j j ≠ 0 := by intro hz; simp [hz] at hd
  refine ⟨X i i, hx, ?_, ?_⟩
  · ext a b
    apply mul_right_cancel₀ hy
    have he := congrArg (fun M => M (a,j) (b,j)) h
    by_cases hab : a = b
    · subst b
      simpa [hd] using he
    · simpa [hab] using he
  · ext a b
    apply mul_left_cancel₀ hx
    have he := congrArg (fun M => M (i,a) (i,b)) h
    by_cases hab : a = b
    · subst b
      simpa [hx] using he
    · simpa [hab] using he

variable {ρ σ : Type*} [Fintype ρ] [Fintype σ]
variable [DecidableEq ρ] [DecidableEq σ] [Nonempty ρ] [Nonempty σ]

/-- Both Gram matrices of each existing factor are scalar identities. -/
theorem factor_grams (A : Matrix ι κ ℂ) (B : Matrix ρ σ ℂ)
    (hl : (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1)
    (hr : (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = 1) :
    ∃ c : ℂ, c ≠ 0 ∧ Aᴴ * A = c • 1 ∧ A * Aᴴ = c • 1 ∧
      Bᴴ * B = c⁻¹ • 1 ∧ B * Bᴴ = c⁻¹ • 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul] at hl hr
  obtain ⟨c, hc, hAc, hBc⟩ := tensor_identity _ _ hl
  obtain ⟨d, hd, hAd, hBd⟩ := tensor_identity _ _ hr
  have hA : A ≠ 0 := by
    intro hz
    have he := congrArg (fun M => M (Classical.choice inferInstance) (Classical.choice inferInstance)) hAc
    simp [hz] at he
    exact hc he.symm
  have he : d • A = c • A := by
    calc
      d • A = (A * Aᴴ) * A := by rw [hAd, Matrix.smul_mul, Matrix.one_mul]
      _ = A * (Aᴴ * A) := Matrix.mul_assoc _ _ _
      _ = c • A := by rw [hAc, Matrix.mul_smul, Matrix.mul_one]
  have hdc : d = c := (smul_left_injective ℂ hA) he
  subst d
  exact ⟨c, hc, hAc, hAd, hBc, hBd⟩

omit [Fintype κ] [DecidableEq ι] [Nonempty ι] in
/-- A nonzero scalar Gram matrix has a strictly positive real scalar. -/
theorem gram_scalar_positive (A : Matrix ι κ ℂ) (c : ℂ) (hc : c ≠ 0)
    (h : Aᴴ * A = c • 1) : ∃ t : ℝ, 0 < t ∧ c = (t : ℂ) := by
  classical
  let j : κ := Classical.choice inferInstance
  have he : (∑ i, star (A i j) * A i j) = c := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrArg (fun M => M j j) h
  have him : c.im = 0 := by
    rw [← he, Complex.im_sum]
    apply Finset.sum_eq_zero
    intro i hi
    simp [Complex.mul_im, mul_comm]
  have hre : 0 ≤ c.re := by
    rw [← he, Complex.re_sum]
    apply Finset.sum_nonneg
    intro i hi
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (A i j).re, sq_nonneg (A i j).im]
  have hrne : c.re ≠ 0 := by
    intro hz
    apply hc
    apply Complex.ext <;> simp [hz, him]
  refine ⟨c.re, lt_of_le_of_ne hre (Ne.symm hrne), ?_⟩
  apply Complex.ext <;> simp [him]

omit [Nonempty ι] [Nonempty κ] in
/-- Two nonzero, equal scalar Gram matrices force equal dimensions. -/
theorem card_eq_of_grams (A : Matrix ι κ ℂ) (c : ℂ) (hc : c ≠ 0)
    (hl : Aᴴ * A = c • 1) (hr : A * Aᴴ = c • 1) :
    Fintype.card ι = Fintype.card κ := by
  have ht := Matrix.trace_mul_comm A Aᴴ
  rw [hl, hr, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    Matrix.trace_one] at ht
  have he : (Fintype.card ι : ℂ) = Fintype.card κ := mul_left_cancel₀ hc ht
  exact_mod_cast he

/-- Tensor unitarity balances both factors and makes their Gram scalars
strictly positive reciprocals. -/
theorem balanced_positive_factors (A : Matrix ι κ ℂ) (B : Matrix ρ σ ℂ)
    (hl : (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1)
    (hr : (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = 1) :
    Fintype.card ι = Fintype.card κ ∧ Fintype.card ρ = Fintype.card σ ∧
    ∃ t : ℝ, 0 < t ∧ Aᴴ * A = (t : ℂ) • 1 ∧ A * Aᴴ = (t : ℂ) • 1 ∧
      Bᴴ * B = ((t : ℂ)⁻¹) • 1 ∧ B * Bᴴ = ((t : ℂ)⁻¹) • 1 := by
  obtain ⟨c, hc, hAl, hAr, hBl, hBr⟩ := factor_grams A B hl hr
  obtain ⟨t, ht, rfl⟩ := gram_scalar_positive A c hc hAl
  exact ⟨card_eq_of_grams A _ hc hAl hAr,
    card_eq_of_grams B _ (inv_ne_zero hc) hBl hBr, t, ht, hAl, hAr, hBl, hBr⟩

omit [Nonempty ι] [Nonempty κ] in
/-- Positive scalar Gram factors normalize to two-sided unitary matrices.
For differently named row and column types the two identities are the
coordinate-independent form of unitarity. -/
theorem normalize_grams (A : Matrix ι κ ℂ) (t : ℝ) (ht : 0 < t)
    (hl : Aᴴ * A = (t : ℂ) • 1) (hr : A * Aᴴ = (t : ℂ) • 1) :
    let U := ((Real.sqrt t : ℂ)⁻¹) • A
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  have hs : (Real.sqrt t : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 ht))
  have hs2 : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt ht)
  have he : (Real.sqrt t : ℂ)⁻¹ * (Real.sqrt t : ℂ)⁻¹ * (t : ℂ) = 1 := by
    rw [← hs2]
    field_simp
  dsimp
  constructor <;>
    simp only [Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, hl, hr, smul_smul, ← mul_assoc, he, one_smul]

/-- Both factors can be normalized, without assuming their dimensions match
in advance. Cardinality equality follows from the same unitarity hypotheses. -/
theorem normalized_factors (A : Matrix ι κ ℂ) (B : Matrix ρ σ ℂ)
    (hl : (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1)
    (hr : (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = 1) :
    ∃ t : ℝ, 0 < t ∧
      let U := ((Real.sqrt t : ℂ)⁻¹) • A
      let V := ((Real.sqrt t⁻¹ : ℂ)⁻¹) • B
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 := by
  obtain ⟨_, _, t, ht, hAl, hAr, hBl, hBr⟩ := balanced_positive_factors A B hl hr
  obtain ⟨hUl, hUr⟩ := normalize_grams A t ht hAl hAr
  have hBl' : Bᴴ * B = ((t⁻¹ : ℝ) : ℂ) • 1 := by simpa using hBl
  have hBr' : B * Bᴴ = ((t⁻¹ : ℝ) : ℂ) • 1 := by simpa using hBr
  obtain ⟨hVl, hVr⟩ := normalize_grams B t⁻¹ (inv_pos.mpr ht) hBl' hBr'
  exact ⟨t, ht, hUl, hUr, hVl, hVr⟩

/-- For qubit-indexed factors, equal dimensions imply equal port counts. -/
theorem qubit_port_balance {a b c d : ℕ}
    (A : Matrix (Bits a) (Bits b) ℂ) (B : Matrix (Bits c) (Bits d) ℂ)
    (hl : (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1)
    (hr : (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = 1) : a = b ∧ c = d := by
  obtain ⟨hA, hB, _⟩ := balanced_positive_factors A B hl hr
  have ha : 2 ^ a = 2 ^ b := by simpa [Bits, Fintype.card_fun] using hA
  have hb : 2 ^ c = 2 ^ d := by simpa [Bits, Fintype.card_fun] using hB
  exact ⟨Nat.pow_right_injective (by decide : 1 < 2) ha,
    Nat.pow_right_injective (by decide : 1 < 2) hb⟩

end AmplitudeNorm.TensorFactorBalance
