import AmplitudeNorm.CoherentUnaryLieRecoveryFiniteOrbitAssembly

/-! Turning a common orthogonal invariant ray pair into a semantic unitary
monomial frame. The frame is not asserted to be a physical gate. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume

theorem vectorPair_reverse (v w : Fin 2 → ℂ) : vectorPair w v = star (vectorPair v w) := by
  simp [vectorPair]; ring

theorem exists_normalizing_scalar (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ vectorPair (c • v) (c • v) = 1 := by
  let q := Complex.normSq (v 0) + Complex.normSq (v 1)
  have hp : vectorPair v v = (q : ℂ) := by
    dsimp [vectorPair,q]
    rw [Complex.ofReal_add,← Complex.mul_conj,← Complex.mul_conj]
    ring
  have hq0 : q ≠ 0 := by
    intro hq
    exact vectorPair_self_ne_zero hv (by rw [hp,hq]; simp)
  have hq : 0 < q := lt_of_le_of_ne
    (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Ne.symm hq0)
  let r := Real.sqrt q
  have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  have hr2 : (r : ℂ)^2 = (q : ℂ) := by exact_mod_cast Real.sq_sqrt (le_of_lt hq)
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  refine ⟨(r : ℂ)⁻¹,inv_ne_zero hrc,?_⟩
  rw [vectorPair_smul_left,vectorPair_smul_right,hp,← hr2]
  simp only [Complex.star_def,map_inv₀,Complex.conj_ofReal]
  field_simp


theorem frame_entry_pair (W M : UnaryMatrix) (i j : Fin 2) :
    (W.conjTranspose * M * W) i j =
      vectorPair (fun k => W k i) (M *ᵥ fun k => W k j) := by
  simp [vectorPair,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    Matrix.conjTranspose_apply]
  ring

/-- Any two nonzero orthogonal rays admit a unitary column frame in which every
map preserving that pair is diagonal or antidiagonal. -/
theorem orthogonal_pair_unitary_monomial_frame (v w : Fin 2 → ℂ)
    (hv : v ≠ 0) (hw : w ≠ 0) (horth : vectorPair v w = 0) :
    ∃ W : UnaryMatrix, W.conjTranspose * W = 1 ∧ W * W.conjTranspose = 1 ∧
      ∀ M : UnaryMatrix, PreservesVectorPair M v w →
        ((W.conjTranspose * M * W) 0 1 = 0 ∧ (W.conjTranspose * M * W) 1 0 = 0) ∨
        ((W.conjTranspose * M * W) 0 0 = 0 ∧ (W.conjTranspose * M * W) 1 1 = 0) := by
  obtain ⟨c,hc,hcv⟩ := exists_normalizing_scalar v hv
  obtain ⟨d,hd,hdw⟩ := exists_normalizing_scalar w hw
  let W : UnaryMatrix := fun i j => ![c • v,d • w] j i
  have hwv : vectorPair w v = 0 := by rw [vectorPair_reverse,horth]; simp
  have h01 : vectorPair (c • v) (d • w) = 0 := by
    rw [vectorPair_smul_left,vectorPair_smul_right,horth]; simp
  have h10 : vectorPair (d • w) (c • v) = 0 := by
    rw [vectorPair_smul_left,vectorPair_smul_right,hwv]; simp
  have hunit : W.conjTranspose * W = 1 := by
    ext i j
    have hh := frame_entry_pair W 1 i j
    simp only [mul_one,Matrix.one_mulVec] at hh
    rw [hh]
    fin_cases i <;> fin_cases j
    · exact hcv
    · exact h01
    · exact h10
    · exact hdw
  refine ⟨W,hunit,(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 2))).mp hunit,?_⟩
  intro M hM
  have hcol0 : (fun k => W k 0) = c • v := rfl
  have hcol1 : (fun k => W k 1) = d • w := rfl
  rcases hM with ⟨a,b,ha,hb⟩ | ⟨a,b,ha,hb⟩
  · left
    constructor
    · rw [frame_entry_pair,hcol0,hcol1,Matrix.mulVec_smul,hb,
        vectorPair_smul_left,vectorPair_smul_right,vectorPair_smul_right,horth]; simp
    · rw [frame_entry_pair,hcol1,hcol0,Matrix.mulVec_smul,ha,
        vectorPair_smul_left,vectorPair_smul_right,vectorPair_smul_right,hwv]; simp
  · right
    constructor
    · rw [frame_entry_pair,hcol0,Matrix.mulVec_smul,ha,
        vectorPair_smul_left,vectorPair_smul_right,vectorPair_smul_right,horth]; simp
    · rw [frame_entry_pair,hcol1,Matrix.mulVec_smul,hb,
        vectorPair_smul_left,vectorPair_smul_right,vectorPair_smul_right,hwv]; simp

/-- The same semantic frame in the Bool-indexed format used by native
monomial-frame exclusion. -/
theorem orthogonal_pair_bool_unitary_frame (v w : Fin 2 → ℂ)
    (hv : v ≠ 0) (hw : w ≠ 0) (horth : vectorPair v w = 0) :
    ∃ V : Matrix Bool Bool ℂ, V.conjTranspose * V = 1 ∧ V * V.conjTranspose = 1 ∧
      ∀ M : UnaryMatrix, PreservesVectorPair M v w →
        ((V.conjTranspose.submatrix finTwoEquiv finTwoEquiv * M *
            V.submatrix finTwoEquiv finTwoEquiv) 0 1 = 0 ∧
          (V.conjTranspose.submatrix finTwoEquiv finTwoEquiv * M *
            V.submatrix finTwoEquiv finTwoEquiv) 1 0 = 0) ∨
        ((V.conjTranspose.submatrix finTwoEquiv finTwoEquiv * M *
            V.submatrix finTwoEquiv finTwoEquiv) 0 0 = 0 ∧
          (V.conjTranspose.submatrix finTwoEquiv finTwoEquiv * M *
            V.submatrix finTwoEquiv finTwoEquiv) 1 1 = 0) := by
  obtain ⟨W,hWl,hWr,hm⟩ := orthogonal_pair_unitary_monomial_frame v w hv hw horth
  let e := Matrix.reindexAlgEquiv ℝ ℂ finTwoEquiv
  let V := e W
  have hVl : V.conjTranspose * V = 1 := by
    change e W.conjTranspose * e W = 1
    rw [← map_mul,hWl,map_one]
  have hVr : V * V.conjTranspose = 1 := by
    change e W * e W.conjTranspose = 1
    rw [← map_mul,hWr,map_one]
  have hback : V.submatrix finTwoEquiv finTwoEquiv = W := by
    ext i j
    change W (finTwoEquiv.symm (finTwoEquiv i)) (finTwoEquiv.symm (finTwoEquiv j)) = W i j
    simp
  refine ⟨V,hVl,hVr,?_⟩
  intro M hM
  rw [← Matrix.conjTranspose_submatrix,hback]
  exact hm M hM

end AmplitudeNorm.CoherentUnaryLieRecovery
