import AmplitudeNorm.CompactGHZNormalForm

/-! Explicit two-dimensional unitary coordinate changes. -/
noncomputable section
namespace AmplitudeNorm.CompactGHZ

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

def IsUnitary (U : QubitMatrix) : Prop := U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1

/-- The SU(2) completion of a unit row. -/
def rowCompletion (a b : ℂ) : QubitMatrix :=
  !![a, b; -(starRingEnd ℂ) b, (starRingEnd ℂ) a]

theorem rowCompletion_unitary (a b : ℂ)
    (h : a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = 1) :
    IsUnitary (rowCompletion a b) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rowCompletion, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    first | linear_combination h | ring

/-- A unit vector can be mapped to the first coordinate by an explicit unitary. -/
theorem unit_vector_to_basis (a b : ℂ)
    (h : a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = 1) :
    ∃ U : QubitMatrix, IsUnitary U ∧ U.mulVec ![a,b] = ![1,0] := by
  refine ⟨rowCompletion ((starRingEnd ℂ) a) ((starRingEnd ℂ) b), ?_, ?_⟩
  · apply rowCompletion_unitary
    simpa [mul_comm] using h
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, rowCompletion, Fin.sum_univ_two]
    · simpa [mul_comm] using h
    · ring

/-- Normalize any nonzero pair and complete it to a unitary first row. -/
theorem nonzero_pair_unitary_row (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ (r : ℂ) (U : QubitMatrix), r ≠ 0 ∧ IsUnitary U ∧
      U 0 0 = a / r ∧ U 0 1 = b / r := by
  let n := Complex.normSq a + Complex.normSq b
  have hn : 0 < n := by
    have ha := Complex.normSq_nonneg a
    have hb := Complex.normSq_nonneg b
    rcases hab with h | h
    · have := Complex.normSq_pos.mpr h
      dsimp [n]; linarith
    · have := Complex.normSq_pos.mpr h
      dsimp [n]; linarith
  let r : ℂ := Real.sqrt n
  have hr : r ≠ 0 := by
    dsimp [r]
    exact_mod_cast (Real.sqrt_pos.mpr hn).ne'
  have hrs : Complex.normSq r = n := by
    simp [r, Complex.normSq_ofReal, Real.mul_self_sqrt hn.le]
  have hnorm : Complex.normSq (a / r) + Complex.normSq (b / r) = 1 := by
    rw [Complex.normSq_div, Complex.normSq_div, hrs, ← add_div]
    exact div_self hn.ne'
  refine ⟨r, rowCompletion (a/r) (b/r), hr, ?_, rfl, rfl⟩
  apply rowCompletion_unitary
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, hnorm]
  rfl

/-- The column orthogonality identity in the order used by partial traces. -/
theorem unitary_columns (U : QubitMatrix) (hU : IsUnitary U) (a b : Fin 2) :
    ∑ i, U i a * (starRingEnd ℂ) (U i b) = if a = b then 1 else 0 := by
  have h := congrFun (congrFun hU.1 b) a
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    mul_comm, eq_comm] using h

/-- Unitary changes preserve all scalar contractions. -/
theorem unitary_contraction (U : QubitMatrix) (hU : IsUnitary U)
    (x y : Fin 2 → ℂ) :
    ∑ i, (∑ a, U i a * x a) * (starRingEnd ℂ) (∑ b, U i b * y b) =
      ∑ a, x a * (starRingEnd ℂ) (y a) := by
  calc
    _ = ∑ a, ∑ b, x a * (starRingEnd ℂ) (y b) *
        (∑ i, U i a * (starRingEnd ℂ) (U i b)) := by
      simp [Fin.sum_univ_two, map_add, map_mul]
      ring
    _ = _ := by simp_rw [unitary_columns U hU]; simp

/-- Any nonzero two-vector can be sent to a nonzero multiple of the first
basis vector, with an actual unitary and no change of tensor interpretation. -/
theorem nonzero_vector_to_axis (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ∃ (U : QubitMatrix) (d : ℂ), IsUnitary U ∧ d ≠ 0 ∧ U.mulVec v = ![d,0] := by
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! h
    apply hv
    ext i
    fin_cases i <;> simp [h]
  obtain ⟨r, V, hr, hV, h₀, h₁⟩ := nonzero_pair_unitary_row (v 0) (v 1) hv'
  have hn : (v 0 / r) * (starRingEnd ℂ) (v 0 / r) +
      (v 1 / r) * (starRingEnd ℂ) (v 1 / r) = 1 := by
    have h := congrFun (congrFun hV.2 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h₀, h₁] using h
  let U := rowCompletion ((starRingEnd ℂ) (v 0 / r)) ((starRingEnd ℂ) (v 1 / r))
  have hU : IsUnitary U := by
    apply rowCompletion_unitary
    simpa [mul_comm] using hn
  have hz : (U.mulVec v) 1 = 0 := by
    simp [U, rowCompletion, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  let d := (U.mulVec v) 0
  have he : U.mulVec v = ![d,0] := by
    ext i
    fin_cases i
    · rfl
    · exact hz
  refine ⟨U, d, hU, ?_, he⟩
  intro hd
  have hzero : U.mulVec v = 0 := by
    rw [he, hd]
    ext i
    fin_cases i <;> rfl
  apply hv
  calc
    v = (1 : QubitMatrix).mulVec v := (Matrix.one_mulVec v).symm
    _ = (U.conjTranspose * U).mulVec v := by rw [hU.1]
    _ = U.conjTranspose.mulVec (U.mulVec v) := (Matrix.mulVec_mulVec v _ _).symm
    _ = 0 := by rw [hzero, Matrix.mulVec_zero]

end AmplitudeNorm.CompactGHZ
