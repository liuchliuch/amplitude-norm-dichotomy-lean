import AmplitudeNorm.CoherentUnaryLieRecoveryCompactNormalizer

/-! Explicit unitary frames for the one-axis split real form. The frame is a
mathematical coordinate change, not an asserted physical operation. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume
attribute [local instance 100] LieRing.ofAssociativeRing

abbrev yAxis : Vector := ![0,1,0]

/-- Universal Pauli sandwich identity. -/
theorem pauli_sandwich (a b : Vector) :
    pauli a * pauli b * pauli a = (2 * (a ⬝ᵥ b)) • pauli a - (a ⬝ᵥ a) • pauli b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, vec3_dotProduct, vecHead, vecTail,
      Complex.real_smul] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- Universal Pauli anticommutator identity. -/
theorem pauli_anticommutator (a b : Vector) :
    pauli a * pauli b + pauli b * pauli a = ((2 * (a ⬝ᵥ b) : ℝ) : ℂ) • (1 : UnaryMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, vec3_dotProduct, vecHead, vecTail] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- The explicit Pauli reflection across the bisector of n and the y-axis.
The exceptional antipodal case uses the x-axis reflection. -/
theorem exists_unitary_axis_to_y {n : Vector} (hn : n ⬝ᵥ n = 1) :
    ∃ U : UnaryMatrix, U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 ∧
      U * pauli n * U.conjTranspose = pauli yAxis := by
  have hncoord : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    simpa [vec3_dotProduct, vecHead, vecTail] using hn
  by_cases he : n 1 = -1
  · have h0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 2)]
    have h2 : n 2 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 2)]
    refine ⟨pauli ![1,0,0], ?_, ?_, ?_⟩
    · simp [pauli_sq, vec3_dotProduct]
    · simp [pauli_sq, vec3_dotProduct]
    · rw [pauli_adjoint, pauli_sandwich]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pauli, vec3_dotProduct, vecHead, vecTail, yAxis, he, h0, h2]
  · have hpos : 0 < 2 * (1 + n 1) := by
      have hy : -1 ≤ n 1 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 2)]
      have hy' : -1 < n 1 := lt_of_le_of_ne hy (Ne.symm he)
      linarith
    let d : ℝ := 2 * (1 + n 1)
    let r : ℝ := (Real.sqrt d)⁻¹
    have hd : 0 < d := hpos
    have hr : r * r * d = 1 := by
      dsimp [r]
      have hs := Real.sq_sqrt hd.le
      have hs0 := Real.sqrt_ne_zero'.mpr hd
      field_simp
      nlinarith
    have haa : (n + yAxis) ⬝ᵥ (n + yAxis) = d := by
      dsimp [d]
      simp [add_dotProduct, dotProduct_add, yAxis, vec3_dotProduct, vecHead, vecTail] at *
      nlinarith
    have hab : 2 * ((n + yAxis) ⬝ᵥ n) = d := by
      dsimp [d]
      simp [add_dotProduct, yAxis, vec3_dotProduct, vecHead, vecTail] at *
      nlinarith
    let U : UnaryMatrix := (r : ℂ) • pauli (n + yAxis)
    have hstar : U.conjTranspose = U := by simp [U, Matrix.conjTranspose_smul]
    have hU : U * U = 1 := by
      simp only [U, Matrix.smul_mul, Matrix.mul_smul, pauli_sq, smul_smul, haa]
      have hrC : (r : ℂ) * ((r : ℂ) * (d : ℂ)) = 1 := by exact_mod_cast (by nlinarith [hr] : r * (r * d) = 1)
      rw [hrC, one_smul]
    refine ⟨U, by rwa [hstar], by rwa [hstar], ?_⟩
    rw [hstar]
    dsimp [U]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [pauli_sandwich, hab, haa, pauli_add]
    have heq : d • (pauli n + pauli yAxis) - d • pauli n = d • pauli yAxis := by module
    rw [heq]
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    have hrC : (r : ℂ) * (r : ℂ) * (d : ℂ) = 1 := by exact_mod_cast hr
    calc
      _ = ((r : ℂ) * (r : ℂ) * (d : ℂ)) * pauli yAxis i j := by ring
      _ = _ := by rw [hrC, one_mul]

/-- Real Pauli coordinates are faithful. -/
theorem pauli_injective : Function.Injective pauli := by
  intro a b h
  have h0 := congrArg (fun M : UnaryMatrix => (M 0 1).re) h
  have h1 := congrArg (fun M : UnaryMatrix => (M 0 1).im) h
  have h2 := congrArg (fun M : UnaryMatrix => (M 0 0).re) h
  simp [pauli] at h0 h1 h2
  ext i
  fin_cases i <;> assumption

/-- A coordinate-free real-form equation separates the toral skew direction
and the perpendicular Hermitian directions. -/
theorem pauli_real_form_equation (n a b : Vector) :
    pauli n * (skewPauli a + pauli b).conjTranspose +
      (skewPauli a + pauli b) * pauli n =
    (2 : ℝ) • pauli (n ⨯₃ a) + ((2 * (n ⬝ᵥ b) : ℝ) : ℂ) • (1 : UnaryMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, skewPauli, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, cross_apply, vec3_dotProduct, vecHead, vecTail, Complex.real_smul] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- Exact intrinsic equation for the arbitrary-axis plane Lie algebra. -/
theorem plane_mem_iff_real_form_equation (L : LieSubalgebra ℝ UnaryMatrix)
    (hstar : AdjointStable L) (htr : ∀ M ∈ L, M.trace = 0)
    {n : Vector} (hn : n ≠ 0) (hK : skewDirections L = Submodule.span ℝ {n})
    (hP : hermitianDirections L = axisPlane n) (M : UnaryMatrix) :
    M ∈ L ↔ M.trace = 0 ∧ pauli n * M.conjTranspose + M * pauli n = 0 := by
  constructor
  · intro hm
    refine ⟨htr M hm, ?_⟩
    obtain ⟨r,p,hp,rfl⟩ := (plane_matrix_mem_iff L hstar htr hK hP M).mp hm
    rw [← skewPauli_smul, pauli_real_form_equation]
    simp [hp]
  · rintro ⟨ht,he⟩
    obtain ⟨a,b,rfl⟩ := tracefree_pauli_decomposition M ht
    rw [pauli_real_form_equation] at he
    have hdot : n ⬝ᵥ b = 0 := by
      have hh := congrArg (fun M : UnaryMatrix => M.trace.re) he
      simp [Matrix.trace_add, Matrix.trace_smul, Complex.real_smul] at hh
      linarith
    have hcross : n ⨯₃ a = 0 := by
      simp only [hdot, mul_zero, Complex.ofReal_zero, zero_smul, add_zero] at he
      have hz : pauli (n ⨯₃ a) = 0 := (smul_eq_zero.mp he).resolve_left (by norm_num)
      exact pauli_injective (hz.trans pauli_zero.symm)
    obtain ⟨r,hr⟩ := CompactUnary.exists_smul_of_cross_zero hn hcross
    apply L.add_mem
    · change a ∈ skewDirections L
      rw [hK, hr]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · change b ∈ hermitianDirections L
      simpa [hP] using hdot

/-- In the y-axis frame the intrinsic equation is exactly entrywise reality,
provided the matrix is traceless. -/
theorem y_real_form_equation_iff (M : UnaryMatrix) (ht : M.trace = 0) :
    pauli yAxis * M.conjTranspose + M * pauli yAxis = 0 ↔ ∀ i j, (M i j).im = 0 := by
  have ht' : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using ht
  have htre := congrArg Complex.re ht'
  have htim := congrArg Complex.im ht'
  constructor
  · intro h
    have h00 := congrArg (fun N : UnaryMatrix => (N 0 0).re) h
    have h01 := congrArg (fun N : UnaryMatrix => (N 0 1).re) h
    have h11 := congrArg (fun N : UnaryMatrix => (N 1 1).re) h
    simp [pauli, yAxis, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h00 h01 h11 htre htim
    intro i j
    fin_cases i <;> fin_cases j
    · change (M 0 0).im = 0; linarith
    · exact h00
    · exact h11
    · change (M 1 1).im = 0; linarith
  · intro him
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [pauli, yAxis, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply, him] at * <;> linarith

/-- Trace is unchanged by a unitary mathematical frame. -/
theorem unitary_frame_trace (U M : UnaryMatrix) (hU : U.conjTranspose * U = 1) :
    (U * M * U.conjTranspose).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, hU, one_mul]

/-- Exact covariance of the intrinsic real-form equation. -/
theorem real_form_equation_covariance (U A M : UnaryMatrix)
    (hU : U.conjTranspose * U = 1) :
    (U * A * U.conjTranspose) * (U * M * U.conjTranspose).conjTranspose +
      (U * M * U.conjTranspose) * (U * A * U.conjTranspose) =
      U * (A * M.conjTranspose + M * A) * U.conjTranspose := by
  have hc (X : UnaryMatrix) : U.conjTranspose * (U * X) = X := by
    rw [← mul_assoc, hU, one_mul]
  simp [Matrix.conjTranspose_mul, mul_assoc, hc, mul_add, add_mul]

/-- Conjugation by a unitary is faithful. -/
theorem unitary_frame_zero_iff (U M : UnaryMatrix) (hU : U.conjTranspose * U = 1) :
    U * M * U.conjTranspose = 0 ↔ M = 0 := by
  constructor
  · intro h
    have he := congrArg (fun N : UnaryMatrix => U.conjTranspose * N * U) h
    have hc (X : UnaryMatrix) : U.conjTranspose * (U * X) = X := by
      rw [← mul_assoc, hU, one_mul]
    simpa [mul_assoc, hc, hU] using he
  · rintro rfl; simp

/-- Arbitrary unit-axis plane branches are exactly real sl₂ after an explicitly
constructed unitary change of coordinates. This is an iff for every matrix,
not merely containment of selected generators. -/
theorem plane_unitarily_real (L : LieSubalgebra ℝ UnaryMatrix)
    (hstar : AdjointStable L) (htr : ∀ M ∈ L, M.trace = 0)
    {n : Vector} (hn : n ⬝ᵥ n = 1) (hK : skewDirections L = Submodule.span ℝ {n})
    (hP : hermitianDirections L = axisPlane n) :
    ∃ U : UnaryMatrix, U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 ∧
      ∀ M : UnaryMatrix, M ∈ L ↔ M.trace = 0 ∧
        ∀ i j, ((U * M * U.conjTranspose) i j).im = 0 := by
  obtain ⟨U,hUl,hUr,haxis⟩ := exists_unitary_axis_to_y hn
  have hn0 : n ≠ 0 := by intro hz; simp [hz] at hn
  refine ⟨U,hUl,hUr,?_⟩
  intro M
  rw [plane_mem_iff_real_form_equation L hstar htr hn0 hK hP M]
  constructor
  · rintro ⟨ht,he⟩
    refine ⟨ht,?_⟩
    apply (y_real_form_equation_iff _ (by rw [unitary_frame_trace U M hUl, ht])).mp
    rw [← haxis, real_form_equation_covariance U (pauli n) M hUl, he]
    simp
  · rintro ⟨ht,hr⟩
    refine ⟨ht,?_⟩
    have he := (y_real_form_equation_iff (U * M * U.conjTranspose)
      (by rw [unitary_frame_trace U M hUl, ht])).mpr hr
    rw [← haxis, real_form_equation_covariance U (pauli n) M hUl] at he
    exact (unitary_frame_zero_iff U _ hUl).mp he

/-- Any nonzero axis has a unit representative without changing its line or plane. -/
theorem exists_unit_axis_same_line_plane {n : Vector} (hn : n ≠ 0) :
    ∃ m : Vector, m ⬝ᵥ m = 1 ∧ Submodule.span ℝ {m} = Submodule.span ℝ {n} ∧
      axisPlane m = axisPlane n := by
  have hd0 : n ⬝ᵥ n ≠ 0 := fun h => hn (dotProduct_self_eq_zero.mp h)
  have hd : 0 < n ⬝ᵥ n := by
    apply lt_of_le_of_ne _ (Ne.symm hd0)
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (n i))
  let r : ℝ := (Real.sqrt (n ⬝ᵥ n))⁻¹
  have hs0 : Real.sqrt (n ⬝ᵥ n) ≠ 0 := Real.sqrt_ne_zero'.mpr hd
  have hr0 : r ≠ 0 := inv_ne_zero hs0
  refine ⟨r • n, ?_, ?_, ?_⟩
  · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hs := Real.sq_sqrt hd.le
    dsimp [r]
    field_simp
    nlinarith
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      have hm : r • n ∈ Submodule.span ℝ {r • n} := Submodule.subset_span (by simp)
      simpa [smul_smul, inv_mul_cancel₀ hr0] using Submodule.smul_mem _ r⁻¹ hm
  · ext x
    simp [axisPlane, smul_dotProduct, hr0]

/-- The complete arbitrary nonzero-axis real-form API, with no normalization
hypothesis left to an external caller. -/
theorem plane_unitarily_real_of_nonzero_axis (L : LieSubalgebra ℝ UnaryMatrix)
    (hstar : AdjointStable L) (htr : ∀ M ∈ L, M.trace = 0)
    {n : Vector} (hn : n ≠ 0) (hK : skewDirections L = Submodule.span ℝ {n})
    (hP : hermitianDirections L = axisPlane n) :
    ∃ U : UnaryMatrix, U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 ∧
      ∀ M : UnaryMatrix, M ∈ L ↔ M.trace = 0 ∧
        ∀ i j, ((U * M * U.conjTranspose) i j).im = 0 := by
  obtain ⟨m,hm,hline,hplane⟩ := exists_unit_axis_same_line_plane hn
  exact plane_unitarily_real L hstar htr hm (hK.trans hline.symm) (hP.trans hplane.symm)

end AmplitudeNorm.CoherentUnaryLieRecovery
