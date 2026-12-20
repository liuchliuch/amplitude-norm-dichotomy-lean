import AmplitudeNorm.CoherentRealFrameRecoveryOpenPencil

/-! Real SL transitivity supplies the reverse inclusion in the real circle.
The zero vector is kept separately, as required for scalar-saturated closures. -/
noncomputable section
namespace AmplitudeNorm.CoherentRealFrameRecovery
open Matrix CoherentUnaryLieResume
open RealComplexControlIntegration

/-- Every nonzero real vector is the first column of a determinant-one matrix. -/
theorem realSL_first_column (a : Fin 2 → ℝ) (ha : a≠0) :
    ∃ g : SpecialLinearGroup (Fin 2) ℝ,
      ((g : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).mulVec ![1,0]=
        fun i => (a i : ℂ) := by
  by_cases h0 : a 0=0
  · have h1 : a 1≠0 := by
      intro h1
      exact ha (by ext i; fin_cases i <;> assumption)
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0,-(a 1)⁻¹;a 1,0]
    have hd : M.det=1 := by simp [M,Matrix.det_fin_two,h1]
    refine ⟨⟨M,hd⟩,?_⟩
    ext i
    fin_cases i <;> simp [M,Matrix.mulVec,dotProduct,Fin.sum_univ_two,h0]
  · let M : Matrix (Fin 2) (Fin 2) ℝ := !![a 0,0;a 1,(a 0)⁻¹]
    have hd : M.det=1 := by simp [M,Matrix.det_fin_two,h0]
    refine ⟨⟨M,hd⟩,?_⟩
    ext i
    fin_cases i <;> simp [M,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- Real projective vectors are exactly nonzero scalar multiples of real vectors;
this explicit normalization retains nonzeroness of an anchor. -/
theorem normalize_real_vector (v : Fin 2 → ℂ) (hv : v≠0)
    (hr : ProjectivelyRealVector v) :
    ∃ c : ℂ, c≠0 ∧ ∃ a : Fin 2 → ℝ, a≠0 ∧ c • v=fun i => (a i : ℂ) := by
  obtain ⟨c,hc,hr⟩ := hr
  let a : Fin 2 → ℝ := fun i => (c*v i).re
  have he : c • v=fun i => (a i : ℂ) := by
    ext i
    apply Complex.ext
    · rfl
    · exact hr i
  have ha : a≠0 := by
    intro hz
    apply hv
    ext i
    have hh := congrFun he i
    have hi := congrFun hz i
    change a i=0 at hi
    simp only [Pi.smul_apply,smul_eq_mul,hi,Complex.ofReal_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hc
  exact ⟨c,hc,a,ha,he⟩

/-- One nonzero real projective anchor and real SL invariance give e₀. -/
theorem e0_available_of_real_anchor (R : Set (Fin 2 → ℂ))
    (hscale : ∀ v∈R, ∀ c : ℂ, c≠0 → c • v∈R)
    (haction : ∀ g : SpecialLinearGroup (Fin 2) ℝ, ∀ v∈R,
      ((g : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).mulVec v∈R)
    (v : Fin 2 → ℂ) (hv : v∈R) (hn : v≠0) (hr : ProjectivelyRealVector v) :
    ![1,0]∈R := by
  obtain ⟨c,hc,a,ha,he⟩ := normalize_real_vector v hn hr
  obtain ⟨g,hg⟩ := realSL_first_column a ha
  have hh := hscale v hv c hc
  rw [he,← hg] at hh
  have hback := haction g⁻¹ _ hh
  rw [Matrix.mulVec_mulVec] at hback
  have hinv : ((g⁻¹ : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal *
      (g : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal=1 := by
    change (realSLtoComplexGL g⁻¹ : UnaryMatrix)*(realSLtoComplexGL g : UnaryMatrix)=1
    rw [map_inv]
    exact Units.inv_mul _
  rw [hinv,Matrix.one_mulVec] at hback
  exact hback

/-- Every real ray is available once e₀ is, using actual group action and scalar
saturation rather than inserting arbitrary preparations. -/
theorem real_vector_available_of_e0 (R : Set (Fin 2 → ℂ))
    (hzero : (0 : Fin 2 → ℂ)∈R)
    (hscale : ∀ v∈R, ∀ c : ℂ, c≠0 → c • v∈R)
    (haction : ∀ g : SpecialLinearGroup (Fin 2) ℝ, ∀ v∈R,
      ((g : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).mulVec v∈R)
    (he0 : ![1,0]∈R) (v : Fin 2 → ℂ) (hr : ProjectivelyRealVector v) : v∈R := by
  by_cases hz : v=0
  · simpa [hz] using hzero
  obtain ⟨c,hc,a,ha,he⟩ := normalize_real_vector v hz hr
  obtain ⟨g,hg⟩ := realSL_first_column a ha
  have hh := haction g _ he0
  rw [hg,← he] at hh
  simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using hscale _ hh c⁻¹ (inv_ne_zero hc)

/-- Affine nonreal exclusion is enough to show every vector lies in the real cone. -/
theorem real_vector_of_affine_exclusion (R : Set (Fin 2 → ℂ))
    (hscale : ∀ v∈R, ∀ c : ℂ, c≠0 → c • v∈R)
    (hexclude : ∀ z : ℂ, ![1,z]∈R → z.im=0)
    (v : Fin 2 → ℂ) (hv : v∈R) : ProjectivelyRealVector v := by
  by_cases h0 : v 0=0
  · by_cases h1 : v 1=0
    · refine ⟨1,one_ne_zero,?_⟩
      intro i; fin_cases i <;> simp [h0,h1]
    · refine ⟨(v 1)⁻¹,inv_ne_zero h1,?_⟩
      intro i; fin_cases i <;> simp [h0,h1]
  · have he : (v 0)⁻¹ • v=![1,v 1/v 0] := by
      ext i; fin_cases i <;> simp [h0,div_eq_mul_inv,mul_comm]
    have hh := hscale v hv (v 0)⁻¹ (inv_ne_zero h0)
    rw [he] at hh
    have him := hexclude _ hh
    refine ⟨(v 0)⁻¹,inv_ne_zero h0,?_⟩
    intro i; fin_cases i
    · simp [h0]
    · simpa [div_eq_mul_inv,mul_comm] using him

/-- Exact circle equality follows from off-circle exclusion and real SL
transitivity, retaining a genuine nonzero preparation as the anchor. -/
theorem real_circle_eq_of_affine_exclusion (R : Set (Fin 2 → ℂ))
    (hzero : (0 : Fin 2 → ℂ)∈R)
    (hscale : ∀ v∈R, ∀ c : ℂ, c≠0 → c • v∈R)
    (haction : ∀ g : SpecialLinearGroup (Fin 2) ℝ, ∀ v∈R,
      ((g : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).mulVec v∈R)
    (hanchor : ∃ v∈R, v≠0)
    (hexclude : ∀ z : ℂ, ![1,z]∈R → z.im=0) :
    ∀ v, v∈R ↔ ProjectivelyRealVector v := by
  have hr := real_vector_of_affine_exclusion R hscale hexclude
  obtain ⟨v,hv,hn⟩ := hanchor
  have he0 := e0_available_of_real_anchor R hscale haction v hv hn (hr v hv)
  exact fun w => ⟨hr w,real_vector_available_of_e0 R hzero hscale haction he0 w⟩

end AmplitudeNorm.CoherentRealFrameRecovery
