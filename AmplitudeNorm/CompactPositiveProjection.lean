import AmplitudeNorm.CompactFlatStateBending

/-! Finite positive matrices whose entries and squared entries are flat are
positive scalar orthogonal projections. No spectral oracle is assumed. -/
noncomputable section
namespace AmplitudeNorm.CompactPositiveProjection
open CompactFlatState CompactFlatUnary
open scoped ComplexOrder MatrixOrder BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

 theorem nonneg_eq_of_normSq_eq {a b : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Complex.normSq a = Complex.normSq b) : a = b := by
  obtain ⟨ha,haz⟩ := Complex.nonneg_iff.mp ha
  obtain ⟨hb,hbz⟩ := Complex.nonneg_iff.mp hb
  rw [Complex.normSq_apply,Complex.normSq_apply,← haz,← hbz] at h
  apply Complex.ext
  · nlinarith
  · exact haz.symm.trans hbz

 theorem positive_row_zero (M : Matrix ι ι ℂ) (hp : M.PosSemidef) (x : ι)
    (hx : M x x = 0) : ∀ y, M x y = 0 := by
  intro y
  rw [← hp.isHermitian.apply x y,positive_column_zero M hp x hx y,star_zero]

/-- Equality in the two-coordinate positive quadratic form forces exact
proportionality of whole columns, including entries outside the minor. -/
theorem saturated_column (M : Matrix ι ι ℂ) (hp : M.PosSemidef) (x y : ι) (c : ℂ)
    (hc : star c = c) (hx : M x x = c) (hy : M y y = c)
    (hxy : star (M x y) * M x y = c*c) (z : ι) :
    M z y * c = M z x * M x y := by
  let v : ι → ℂ := Pi.single y c - Pi.single x (M x y)
  have hq : star v ⬝ᵥ M.mulVec v = 0 := by
    dsimp only [v]
    simp only [star_sub,Pi.star_single,Matrix.mulVec_sub,sub_dotProduct,single_dotProduct,
      Pi.sub_apply,Matrix.mulVec_single,Pi.smul_apply,Matrix.col_apply,op_smul_eq_mul]
    rw [hc,hx,hy,← hp.isHermitian.apply y x]
    linear_combination -c * hxy
  have hk := hp.dotProduct_mulVec_zero_iff.mp hq
  have hh := congrFun hk z
  simpa only [v,Matrix.mulVec_sub,Matrix.mulVec_single,Pi.sub_apply,Matrix.col_apply,
    Pi.smul_apply,op_smul_eq_mul,Pi.zero_apply,sub_eq_zero] using hh

 theorem saturated_row (M : Matrix ι ι ℂ) (hp : M.PosSemidef) (x z : ι) (c : ℂ)
    (hc : star c = c) (hx : M x x = c) (hz : M z z = c)
    (hxz : star (M x z) * M x z = c*c) (y : ι) :
    M z y * c = M z x * M x y := by
  have h := congrArg star (saturated_column M hp x z c hc hx hz hxz y)
  simpa only [star_mul,hc,hp.isHermitian.apply,mul_comm] using h


 theorem diagonal_ne_zero (M : Matrix ι ι ℂ) (hp : M.PosSemidef) {x y : ι}
    (hxy : M x y ≠ 0) : M x x ≠ 0 := by
  intro hx
  exact hxy (positive_row_zero M hp x hx y)

omit [DecidableEq ι] in
theorem square_diagonal (M : Matrix ι ι ℂ) (hp : M.PosSemidef) (x : ι) :
    (M*M) x x = ((∑ z, Complex.normSq (M z x) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Complex.normSq_eq_conj_mul_self]
  rw [← hp.isHermitian.apply x z]
  rfl

omit [DecidableEq ι] in
theorem square_diagonal_ne_zero (M : Matrix ι ι ℂ) (hp : M.PosSemidef) (x : ι)
    (hx : M x x ≠ 0) : (M*M) x x ≠ 0 := by
  rw [square_diagonal M hp x,Complex.ofReal_ne_zero]
  apply ne_of_gt
  exact Finset.sum_pos' (fun z _ => Complex.normSq_nonneg _)
    ⟨x,Finset.mem_univ x,Complex.normSq_pos.mpr hx⟩

/-- Every row of a flat positive matrix is already an eigenrow of its square.
This avoids choosing a Gram basis or enumerating support blocks. -/
theorem square_row (M : Matrix ι ι ℂ) (hp : M.PosSemidef) (hf : MatrixFlat M)
    (x y : ι) (hx : M x x ≠ 0) :
    (M*M) x y * M x x = (M*M) x x * M x y := by
  simp only [Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hxz : M x z = 0
  · simp [hxz]
  have hzz := diagonal_ne_zero M hp
    (show M z x ≠ 0 by simpa only [← hp.isHermitian.apply z x,star_ne_zero] using hxz)
  have hdiag : M z z = M x x := nonneg_eq_of_normSq_eq hp.diag_nonneg hp.diag_nonneg
    (hf z z x x hzz hx)
  have hnorm : star (M x z)*M x z=M x x*M x x := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) (hf x z x x hxz hx)
    simpa only [Complex.normSq_eq_conj_mul_self,← Complex.star_def,hp.isHermitian.apply x x] using h
  have hs := saturated_row M hp x z (M x x) (hp.isHermitian.apply x x) rfl hdiag hnorm y
  linear_combination M x z * hs

/-- Flatness of the positive square makes the row eigenvalue common. -/
theorem flat_square_scalar (M : Matrix ι ι ℂ) (hp : M.PosSemidef) (hn : M ≠ 0)
    (hf : MatrixFlat M) (hsf : MatrixFlat (M*M)) :
    ∃ c : ℝ, 0 < c ∧ M*M = (c : ℂ) • M := by
  have hdiag : ∃ x, M x x ≠ 0 := by
    by_contra h
    push Not at h
    apply hn
    ext x y
    exact positive_row_zero M hp x (h x) y
  obtain ⟨a,ha⟩ := hdiag
  have hp2 : (M*M).PosSemidef := by
    simpa only [hp.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self M
  have ha2 := square_diagonal_ne_zero M hp a ha
  have har : 0 < (M a a).re := by
    have h := Complex.nonneg_iff.mp (hp.diag_nonneg (i := a))
    have he : (M a a).re ≠ 0 := by
      intro hr
      apply ha
      apply Complex.ext <;> simp_all
    exact lt_of_le_of_ne h.1 (Ne.symm he)
  have ha2r : 0 < ((M*M) a a).re := by
    have h := Complex.nonneg_iff.mp (hp2.diag_nonneg (i := a))
    have he : ((M*M) a a).re ≠ 0 := by
      intro hr
      apply ha2
      apply Complex.ext <;> simp_all
    exact lt_of_le_of_ne h.1 (Ne.symm he)
  refine ⟨((M*M) a a).re / (M a a).re,div_pos ha2r har,?_⟩
  have hc : ((((M*M) a a).re / (M a a).re : ℝ) : ℂ) = (M*M) a a / M a a := by
    rw [Complex.ofReal_div]
    congr 1
    · exact (Complex.eq_re_of_ofReal_le (hp2.diag_nonneg (i := a))).symm
    · exact (Complex.eq_re_of_ofReal_le (hp.diag_nonneg (i := a))).symm
  rw [hc]
  ext x y
  simp only [Matrix.smul_apply,smul_eq_mul]
  by_cases hx : M x x = 0
  · have hr := positive_row_zero M hp x hx
    simp [Matrix.mul_apply,hr]
  · have hd : M x x = M a a := nonneg_eq_of_normSq_eq hp.diag_nonneg hp.diag_nonneg
      (hf x x a a hx ha)
    have hd2 : (M*M) x x = (M*M) a a :=
      nonneg_eq_of_normSq_eq hp2.diag_nonneg hp2.diag_nonneg
        (hsf x x a a (square_diagonal_ne_zero M hp x hx) ha2)
    have he := square_row M hp hf x y hx
    rw [hd,hd2] at he
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff ha).mpr he


omit [DecidableEq ι] in
/-- Scalar-idempotence gives an explicit Hermitian orthogonal projection. -/
theorem scalar_projection_of_square (M : Matrix ι ι ℂ) (hp : M.PosSemidef)
    (c : ℝ) (hc : 0 < c) (he : M*M = (c : ℂ) • M) :
    ∃ P : Matrix ι ι ℂ, P.IsHermitian ∧ P*P=P ∧ M=(c : ℂ) • P := by
  have hcn : (c : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  refine ⟨(c : ℂ)⁻¹ • M,?_,?_,?_⟩
  · change (((c : ℂ)⁻¹ • M).conjTranspose) = (c : ℂ)⁻¹ • M
    simp [Matrix.conjTranspose_smul,hp.isHermitian.eq]
  · rw [Matrix.smul_mul,Matrix.mul_smul,he,smul_smul,smul_smul]
    congr 1
    field_simp
  · rw [smul_smul,mul_inv_cancel₀ hcn,one_smul]

/-- Every nonzero positive physical gadget has a common positive square
scale, derived from actual flatness of itself and its actual composition. -/
theorem gadget_square_scalar {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (T : Gadget (DaggerLibrary.library G) n n) (hp : T.matrix.PosSemidef)
    (hT : T.matrix ≠ 0) : ∃ c : ℝ, 0 < c ∧ T.matrix*T.matrix=(c : ℂ) • T.matrix := by
  apply flat_square_scalar T.matrix hp hT (gadget_flat hcoh hf hn T)
  simpa only [GadgetComposition.compose_matrix] using
    gadget_flat hcoh hf hn (GadgetComposition.compose T T)

/-- The exact positive-projection lemma of computational-ray rigidity.
The projection is mathematical; no normalization is added to the gadget API. -/
theorem gadget_positive_projection {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (T : Gadget (DaggerLibrary.library G) n n) (hp : T.matrix.PosSemidef)
    (hT : T.matrix ≠ 0) :
    ∃ c : ℝ, 0<c ∧ ∃ P : QMatrix n,
      P.IsHermitian ∧ P*P=P ∧ T.matrix=(c : ℂ) • P := by
  obtain ⟨c,hc,he⟩ := gadget_square_scalar hcoh hf hn T hp hT
  exact ⟨c,hc,scalar_projection_of_square T.matrix hp c hc he⟩

end AmplitudeNorm.CompactPositiveProjection
