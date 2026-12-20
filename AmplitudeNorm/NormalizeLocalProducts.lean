import AmplitudeNorm.LocalProductMatrices
import AmplitudeNorm.TensorFactorBalance

namespace AmplitudeNorm.NormalizeLocalProducts
open scoped BigOperators Matrix
open LocalProductMatrices

noncomputable def permuteBits {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Bits n) where
  toFun x i := x (p i)
  invFun x i := x (p.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- Exact Gram factorization of a literal local product, including its global scalar. -/
theorem gram_local_product {n : ℕ} (U : QMatrix n) (p : Equiv.Perm (Fin n))
    (c : ℂ) (B : Fin n → Matrix Bool Bool ℂ)
    (hU : ∀ y x, U y x = c * ∏ i, B i (y (p i)) (x i)) (x z : Bits n) :
    (U.conjTranspose * U) x z = (star c * c) *
      ∏ i, ((B i).conjTranspose * B i) (x i) (z i) := by
  classical
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hU, star_mul, star_prod]
  calc
    _ = (star c * c) * ∑ y : Bits n, ∏ i, star (B i (y (p i)) (x i)) * B i (y (p i)) (z i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.prod_mul_distrib]
      ring
    _ = (star c * c) * ∑ y : Bits n, ∏ i, star (B i (y i) (x i)) * B i (y i) (z i) := by
      congr 1
      exact Equiv.sum_comp (permuteBits p) (fun y => ∏ i, star (B i (y i) (x i)) * B i (y i) (z i))
    _ = _ := by rw [Fintype.prod_sum]

/-- A scalar-weighted product Gram equal to the identity forces each local
Gram to be a nonzero scalar identity. -/
theorem local_grams_scalar {n : ℕ} (U : QMatrix n) (p : Equiv.Perm (Fin n))
    (c : ℂ) (B : Fin n → Matrix Bool Bool ℂ)
    (hU : ∀ y x, U y x = c * ∏ i, B i (y (p i)) (x i))
    (hl : U.conjTranspose * U = 1) (i : Fin n) :
    ∃ t : ℝ, 0 < t ∧ (B i).conjTranspose * B i = (t : ℂ) • 1 := by
  classical
  let G := fun j => (B j).conjTranspose * B j
  let w := (star c * c) * ∏ j ∈ Finset.univ.erase i, G j false false
  have he (a b : Bool) : w * G i a b = if a = b then 1 else 0 := by
    let x : Bits n := Function.update (fun _ => false) i a
    let z : Bits n := Function.update (fun _ => false) i b
    have h := gram_local_product U p c B hU x z
    rw [hl, Matrix.one_apply] at h
    have hxz : x = z ↔ a = b := by
      constructor
      · intro he
        simpa [x, z] using congrFun he i
      · rintro rfl
        rfl
    have hp : (∏ j, G j (x j) (z j)) = G i a b * ∏ j ∈ Finset.univ.erase i, G j false false := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => G j (x j) (z j)) (Finset.mem_univ i)]
      simp only [x, z, Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    change (if x = z then 1 else 0) = (star c * c) * ∏ j, G j (x j) (z j) at h
    rw [hp] at h
    simp only [hxz] at h
    dsimp [w]
    calc
      _ = (star c * c) * (G i a b * ∏ j ∈ Finset.univ.erase i, G j false false) := by change ((star c * c) * _) * _ = _; ring
      _ = _ := h.symm
  have hw : w ≠ 0 := by
    have h := he false false
    simp only [ite_true] at h
    exact left_ne_zero_of_mul (h ▸ one_ne_zero)
  have ht : G i false false ≠ 0 := by
    have h := he false false
    simp only [ite_true] at h
    exact right_ne_zero_of_mul (h ▸ one_ne_zero)
  have hg : G i = (G i false false) • 1 := by
    ext a b
    apply mul_left_cancel₀ hw
    rw [he a b]
    by_cases hab : a = b
    · subst b
      simpa using (he false false).symm
    · simp [hab]
  obtain ⟨t, htpos, hteq⟩ := TensorFactorBalance.gram_scalar_positive (B i) (G i false false) ht hg
  exact ⟨t, htpos, hteq ▸ hg⟩

/-- A square matrix with a nonzero scalar left Gram has the same right Gram. -/
theorem right_gram_of_left (B : Matrix Bool Bool ℂ) (t : ℝ) (ht : 0 < t)
    (h : B.conjTranspose * B = (t : ℂ) • 1) : B * B.conjTranspose = (t : ℂ) • 1 := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  have hl : ((t : ℂ)⁻¹ • B.conjTranspose) * B = 1 := by
    rw [Matrix.smul_mul, h, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  have hr := mul_eq_one_comm.mp hl
  have he := congrArg (fun M : Matrix Bool Bool ℂ => (t : ℂ) • M) hr
  simpa only [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht0, one_smul] using he

/-- Full normalization of every literal local matrix product that is unitary.
The resulting global scalar has norm one, including the empty-wire case. -/
theorem normalize_local_product {n : ℕ} (U : QMatrix n) (p : Equiv.Perm (Fin n))
    (c : ℂ) (B : Fin n → Matrix Bool Bool ℂ)
    (hU : ∀ y x, U y x = c * ∏ i, B i (y (p i)) (x i))
    (hl : U.conjTranspose * U = 1) : IsLocalUnitaryPermutation U := by
  classical
  choose t ht hG using local_grams_scalar U p c B hU hl
  let s : Fin n → ℂ := fun i => (Real.sqrt (t i) : ℂ)
  let A : Fin n → Matrix Bool Bool ℂ := fun i => (s i)⁻¹ • B i
  have hs : ∀ i, s i ≠ 0 := by
    intro i
    change (Real.sqrt (t i) : ℂ) ≠ 0
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (ht i)))
  have hA : ∀ i, (A i).conjTranspose * A i = 1 ∧ A i * (A i).conjTranspose = 1 := by
    intro i
    exact TensorFactorBalance.normalize_grams (B i) (t i) (ht i) (hG i)
      (right_gram_of_left (B i) (t i) (ht i) (hG i))
  have hrec : ∀ i, B i = s i • A i := by
    intro i
    simp [A, smul_smul, mul_inv_cancel₀ (hs i)]
  let d : ℂ := c * ∏ i, s i
  have hnew : ∀ y x, U y x = d * ∏ i, A i (y (p i)) (x i) := by
    intro y x
    rw [hU]
    simp_rw [hrec, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib]
    exact (mul_assoc c (∏ i, s i) (∏ i, A i (y (p i)) (x i))).symm
  have hd : ‖d‖ = 1 := by
    have h := gram_local_product U p d A hnew (fun _ => false) (fun _ => false)
    rw [hl, Matrix.one_apply_eq] at h
    simp only [fun i => (hA i).1, Matrix.one_apply_eq, Finset.prod_const_one, mul_one] at h
    have hh := congrArg norm h
    simp only [norm_one, norm_mul, norm_star] at hh
    nlinarith [norm_nonneg d]
  exact ⟨p, d, A, hd, hA, hnew⟩

end AmplitudeNorm.NormalizeLocalProducts
