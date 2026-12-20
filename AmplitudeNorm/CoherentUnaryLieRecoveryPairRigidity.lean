import AmplitudeNorm.CoherentUnaryLieRecoveryAvailableSequence

/-! Two-ray rigidity under adjoint closure. No reversible positive filter is
assumed: trace excludes a swapped adjoint, and the adjoint identity then makes
distinct common eigendirections orthogonal. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume
open ComplexOrder


def vectorPair (v w : Fin 2 → ℂ) : ℂ := star v 0 * w 0 + star v 1 * w 1

theorem vectorPair_self_ne_zero {v : Fin 2 → ℂ} (hv : v ≠ 0) : vectorPair v v ≠ 0 := by
  have hh : star v ⬝ᵥ v ≠ 0 := by
    intro h
    exact hv (dotProduct_star_self_eq_zero.mp h)
  simpa [vectorPair,dotProduct,Fin.sum_univ_two] using hh

theorem vectorPair_adjoint (M : UnaryMatrix) (v w : Fin 2 → ℂ) :
    vectorPair (M *ᵥ v) w = vectorPair v (M.conjTranspose *ᵥ w) := by
  simp [vectorPair,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.conjTranspose_apply]
  ring

theorem vectorPair_smul_left (c : ℂ) (v w : Fin 2 → ℂ) :
    vectorPair (c • v) w = star c * vectorPair v w := by
  simp [vectorPair]; ring

theorem vectorPair_smul_right (c : ℂ) (v w : Fin 2 → ℂ) :
    vectorPair v (c • w) = c * vectorPair v w := by
  simp [vectorPair]; ring

/-- A linear map swapping two distinct rays has trace zero. -/
theorem trace_zero_of_swap_eigenrays (M : UnaryMatrix) (v w : Fin 2 → ℂ)
    (hd : v 0 * w 1 ≠ w 0 * v 1) (a b : ℂ)
    (hv : M *ᵥ v = a • w) (hw : M *ᵥ w = b • v) : M.trace = 0 := by
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hw 0
  have h3 := congrFun hw 1
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul] at h0 h1 h2 h3
  apply (mul_eq_zero.mp (show M.trace * (v 0 * w 1 - w 0 * v 1) = 0 from ?_)).resolve_right
    (sub_ne_zero.mpr hd)
  simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two]
  linear_combination w 1 * h0 - w 0 * h1 - v 1 * h2 + v 0 * h3

/-- If a vector is an eigenvector of a matrix and its adjoint, their eigenvalues
are complex conjugates. -/
theorem adjoint_eigenvalue_eq_star (M : UnaryMatrix) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (a c : ℂ) (ha : M *ᵥ v = a • v) (hc : M.conjTranspose *ᵥ v = c • v) :
    c = star a := by
  have hh := vectorPair_adjoint M v v
  rw [ha,hc,vectorPair_smul_left,vectorPair_smul_right] at hh
  exact (mul_right_cancel₀ (vectorPair_self_ne_zero hv) hh).symm

/-- Two distinct eigendirections are orthogonal once the adjoint fixes the
first. This is the elementary normality argument without a spectral theorem. -/
theorem orthogonal_of_adjoint_fixed_eigenrays (M : UnaryMatrix)
    (v w : Fin 2 → ℂ) (hv : v ≠ 0) (a b c : ℂ) (hab : a ≠ b)
    (ha : M *ᵥ v = a • v) (hb : M *ᵥ w = b • w)
    (hc : M.conjTranspose *ᵥ v = c • v) : vectorPair v w = 0 := by
  have hca := adjoint_eigenvalue_eq_star M v hv a c ha hc
  have hh := vectorPair_adjoint M.conjTranspose v w
  rw [Matrix.conjTranspose_conjTranspose,hc,hb,vectorPair_smul_left,vectorPair_smul_right,hca,star_star] at hh
  exact (mul_eq_zero.mp (show (a-b) * vectorPair v w = 0 by linear_combination hh)).resolve_left
    (sub_ne_zero.mpr hab)

/-- The paper's two-point step: a nonscalar pointwise stabilizer with nonzero
trace, whose adjoint preserves the same unordered pair, forces orthogonality.
No nonunitary Gram or positive reversible filter is required. -/
theorem two_ray_adjoint_rigidity (M : UnaryMatrix) (v w : Fin 2 → ℂ)
    (hv : v ≠ 0) (hd : v 0 * w 1 ≠ w 0 * v 1)
    (a b : ℂ) (hab : a ≠ b) (htrace : M.trace ≠ 0)
    (ha : M *ᵥ v = a • v) (hb : M *ᵥ w = b • w)
    (hstar : (∃ c d : ℂ, M.conjTranspose *ᵥ v = c • v ∧ M.conjTranspose *ᵥ w = d • w) ∨
      (∃ c d : ℂ, M.conjTranspose *ᵥ v = c • w ∧ M.conjTranspose *ᵥ w = d • v)) :
    vectorPair v w = 0 := by
  rcases hstar with ⟨c,d,hc,hd'⟩ | ⟨c,d,hc,hd'⟩
  · exact orthogonal_of_adjoint_fixed_eigenrays M v w hv a b c hab ha hb hc
  · have hz := trace_zero_of_swap_eigenrays M.conjTranspose v w hd c d hc hd'
    apply False.elim
    apply htrace
    simpa using congrArg star hz

/-- Two projectively distinct vectors detect a linear map. -/
theorem matrix_zero_of_two_vectors (M : UnaryMatrix) (v w : Fin 2 → ℂ)
    (hd : v 0 * w 1 ≠ w 0 * v 1) (hv : M *ᵥ v = 0) (hw : M *ᵥ w = 0) : M = 0 := by
  ext i j
  have h0 := congrFun hv i
  have h1 := congrFun hw i
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.zero_apply] at h0 h1
  change M i j = 0
  apply (mul_eq_zero.mp (show M i j * (v 0 * w 1 - w 0 * v 1) = 0 from ?_)).resolve_right
    (sub_ne_zero.mpr hd)
  fin_cases j
  · change M i 0 * (v 0 * w 1 - w 0 * v 1) = 0
    linear_combination w 1 * h0 - v 1 * h1
  · change M i 1 * (v 0 * w 1 - w 0 * v 1) = 0
    linear_combination -w 0 * h0 + v 0 * h1

theorem trace_of_two_eigenvectors (M : UnaryMatrix) (v w : Fin 2 → ℂ)
    (hd : v 0 * w 1 ≠ w 0 * v 1) (a b : ℂ)
    (hv : M *ᵥ v = a • v) (hw : M *ᵥ w = b • w) : M.trace = a + b := by
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hw 0
  have h3 := congrFun hw 1
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.smul_apply,smul_eq_mul] at h0 h1 h2 h3
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (M.trace-(a+b)) * (v 0 * w 1 - w 0 * v 1) = 0 from ?_)).resolve_right
    (sub_ne_zero.mpr hd)
  simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two]
  linear_combination w 1 * h0 - w 0 * h1 - v 1 * h2 + v 0 * h3

/-- An adjoint cannot interchange two eigenrays of a nonzero matrix. In the
only trace-compatible case the matrix would anticommute with its adjoint,
forcing its squared Hilbert--Schmidt norm to vanish. -/
theorem adjoint_cannot_swap_eigenrays (M : UnaryMatrix) (hM : M ≠ 0)
    (v w : Fin 2 → ℂ) (hd : v 0 * w 1 ≠ w 0 * v 1)
    (a b c d : ℂ) (ha : M *ᵥ v = a • v) (hb : M *ᵥ w = b • w)
    (hc : M.conjTranspose *ᵥ v = c • w) (he : M.conjTranspose *ᵥ w = d • v) : False := by
  have htrace : M.trace = 0 := by
    have hz := trace_zero_of_swap_eigenrays M.conjTranspose v w hd c d hc he
    simpa using congrArg star hz
  have hab : a + b = 0 := (trace_of_two_eigenvectors M v w hd a b ha hb).symm.trans htrace
  have hb' : b = -a := by linear_combination hab
  have hanti : M * M.conjTranspose + M.conjTranspose * M = 0 := by
    apply matrix_zero_of_two_vectors _ v w hd
    · simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec,ha,hc,Matrix.mulVec_smul,hb]
      rw [hb']
      module
    · simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec,hb,he,Matrix.mulVec_smul,ha]
      rw [hb']
      module
  have ht := congrArg Matrix.trace hanti
  rw [Matrix.trace_add,Matrix.trace_mul_comm M M.conjTranspose,Matrix.trace_zero] at ht
  apply hM
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  linear_combination (1/2 : ℂ) * ht

/-- Strong two-ray adjoint rigidity: nonzero trace is unnecessary. Positivity
excludes the swapped-adjoint case even when the eigenvalue ratio is minus one. -/
theorem two_ray_adjoint_rigidity_without_trace (M : UnaryMatrix) (hM : M ≠ 0)
    (v w : Fin 2 → ℂ) (hv : v ≠ 0) (hd : v 0 * w 1 ≠ w 0 * v 1)
    (a b : ℂ) (hab : a ≠ b) (ha : M *ᵥ v = a • v) (hb : M *ᵥ w = b • w)
    (hstar : (∃ c d : ℂ, M.conjTranspose *ᵥ v = c • v ∧ M.conjTranspose *ᵥ w = d • w) ∨
      (∃ c d : ℂ, M.conjTranspose *ᵥ v = c • w ∧ M.conjTranspose *ᵥ w = d • v)) :
    vectorPair v w = 0 := by
  rcases hstar with ⟨c,d,hc,hd'⟩ | ⟨c,d,hc,hd'⟩
  · exact orthogonal_of_adjoint_fixed_eigenrays M v w hv a b c hab ha hb hc
  · exact (adjoint_cannot_swap_eigenrays M hM v w hd a b c d ha hb hc hd').elim

end AmplitudeNorm.CoherentUnaryLieRecovery
