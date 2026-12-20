import AmplitudeNorm.RealComplexControlIntegration

namespace AmplitudeNorm.DeterminantOneSigns
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite even-sign group, represented by actual determinant-one real matrices. -/
def signs : Subgroup (ι → ℤˣ) where
  carrier := {d | ∏ i, d i = 1}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb; change (∏ i, a i * b i) = 1; rw [Finset.prod_mul_distrib, ha, hb, one_mul]
  inv_mem' := by intro a ha; change (∏ i, (a i)⁻¹) = 1; rw [Finset.prod_inv_distrib, ha, inv_one]

noncomputable instance : Fintype (signs (ι := ι)) := Fintype.ofFinite _

def flipPair (i k : ι) : ι → ℤˣ :=
  fun j => (if j = i then -1 else 1) * (if j = k then -1 else 1)

theorem flipPair_mem (i k : ι) : flipPair i k ∈ signs := by
  change (∏ j, (if j = i then (-1 : ℤˣ) else 1) * (if j = k then -1 else 1)) = 1
  rw [Finset.prod_mul_distrib]
  simp

noncomputable def pair (i k : ι) : signs (ι := ι) := ⟨flipPair i k, flipPair_mem i k⟩

def value (d : signs (ι := ι)) (i : ι) : ℝ := ((d.val i : ℤ) : ℝ)

@[simp] theorem value_mul (d e : signs (ι := ι)) (i : ι) :
    value (d*e) i = value d i * value e i := by
  simp [value]

@[simp] theorem value_sq (d : signs (ι := ι)) (i : ι) : value d i * value d i = 1 := by
  rcases Int.units_eq_one_or (d.val i) with h | h <;> simp [value,h]

@[simp] theorem value_pair_left {i k : ι} (h : i ≠ k) : value (pair i k) i = -1 := by
  simp [value,pair,flipPair,h]

@[simp] theorem value_pair_other {i j k : ι} (hji : j ≠ i) (hjk : j ≠ k) :
    value (pair i k) j = 1 := by
  simp [value,pair,flipPair,hji,hjk]

noncomputable def matrix (d : signs (ι := ι)) : Matrix.SpecialLinearGroup ι ℝ :=
  ⟨Matrix.diagonal (value d), by
    rw [Matrix.det_diagonal]
    have h : (∏ i, d.val i) = 1 := d.property
    have hc := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) h
    simpa [value] using hc⟩

/-- An even sign change distinguishes any two coordinates when a third is available. -/
theorem offdiagonal_sum_zero {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ d : signs (ι := ι), value d i * value d j) = 0 := by
  let f : signs (ι := ι) → ℝ := fun d => value d i * value d j
  have hs : (∑ d, f d) = ∑ d, -f d := by
    apply Fintype.sum_equiv (Equiv.mulLeft (pair i k))
    intro d
    dsimp [f]
    simp [hij.symm,hik,hjk]
  rw [Finset.sum_neg_distrib] at hs
  linarith

@[simp] theorem matrix_inverse (d : signs (ι := ι)) : (matrix d)⁻¹ = matrix d := by
  apply inv_eq_of_mul_eq_one_left
  apply Subtype.ext
  change Matrix.diagonal (value d) * Matrix.diagonal (value d) = 1
  rw [Matrix.diagonal_mul_diagonal]
  simp

/-- The first genuine finite twirl eliminates all offdiagonal entries. -/
theorem diagonal_twirl (M : Matrix ι ι ℝ)
    (hthird : ∀ i j : ι, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k) :
    (∑ d : signs (ι := ι), (matrix d : Matrix ι ι ℝ) * M *
      (↑((matrix d)⁻¹) : Matrix ι ι ℝ)) =
    (Fintype.card (signs (ι := ι)) : ℝ) • Matrix.diagonal M.diag := by
  ext i j
  simp only [Matrix.sum_apply, matrix_inverse]
  change (∑ d : signs (ι := ι),
    (Matrix.diagonal (value d) * M * Matrix.diagonal (value d)) i j) = _
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.diag_apply, smul_eq_mul]
    have he (d : signs (ι := ι)) : value d i * M i i * value d i = M i i := by
      calc
        _ = (value d i * value d i) * M i i := by ring
        _ = _ := by rw [value_sq,one_mul]
    simp [he]
  · obtain ⟨k,hik,hjk⟩ := hthird i j hij
    have he (d : signs (ι := ι)) : value d i * M i j * value d j =
        (value d i * value d j) * M i j := by ring
    simp only [he, ← Finset.sum_mul, offdiagonal_sum_zero hij hik hjk, zero_mul,
      Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij, smul_zero]

end AmplitudeNorm.DeterminantOneSigns
