import AmplitudeNorm.CoherentControlRays
import AmplitudeNorm.CoherentControlPositiveWords
import AmplitudeNorm.PhysicalFlowClosure

/-! Reversible unary contractions. The two measured branches remain separate
physical words; their completeness identity is used only in matrix algebra. -/
noncomputable section
namespace AmplitudeNorm.CoherentControl
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Scalar normalization is external to the physical circuit syntax. -/
theorem physicalClosure_smul {G : Library} {n : ℕ} {M : QMatrix n}
    (hM : M ∈ PhysicalFlowClosure.physicalClosure G n) (c : ℂ) (hc : c ≠ 0) :
    c • M ∈ PhysicalFlowClosure.physicalClosure G n := by
  have hscalar : c • (1 : QMatrix n) ∈ PhysicalFlowClosure.physicalClosure G n := by
    apply Submonoid.le_topologicalClosure (PhysicalFlowClosure.actual G n)
    refine ⟨GadgetNetwork.identity G n, c, hc, ?_⟩
    simp [GadgetNetwork.identity_matrix]
  simpa only [Matrix.smul_mul, Matrix.one_mul] using
    (PhysicalFlowClosure.physicalClosure G n).mul_mem hscalar hM

/-- A fixed similarity is a proof coordinate system, not an available gate. -/
def diagonalFlow (W V : QMatrix 1) (t : ℝ) : QMatrix 1 :=
  W * Matrix.diagonal (fun x : Bits 1 => if x 0 then 1 else (Real.exp t : ℂ)) * V

theorem diagonalFlow_continuous (W V : QMatrix 1) : Continuous (diagonalFlow W V) := by
  unfold diagonalFlow
  apply Continuous.matrix_mul
  · apply continuous_const.matrix_mul
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [Matrix.diagonal_apply]
    split_ifs <;> fun_prop
  · exact continuous_const

theorem diagonalFlow_zero (W V : QMatrix 1) (hWV : W * V = 1) :
    diagonalFlow W V 0 = 1 := by
  simpa only [diagonalFlow, Real.exp_zero, Complex.ofReal_one, ite_self,
    Matrix.diagonal_one, Matrix.mul_one] using hWV

theorem similarity_mul (W V A B : QMatrix 1) (hVW : V * W = 1) :
    (W * A * V) * (W * B * V) = W * (A * B) * V := by
  calc
    _ = W * A * (V * W) * B * V := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hVW]; simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem diagonalFlow_add (W V : QMatrix 1) (hVW : V * W = 1) (s t : ℝ) :
    diagonalFlow W V (s + t) = diagonalFlow W V s * diagonalFlow W V t := by
  rw [diagonalFlow, diagonalFlow, diagonalFlow, similarity_mul W V _ _ hVW,
    Matrix.diagonal_mul_diagonal]
  congr 3
  funext x
  cases h : x 0 <;> simp [h, Real.exp_add]

/-- A scalar multiple of a one-parameter letter has its ordinary inverse in S
once the negative parameter has been obtained from positive-word closure. -/
theorem scaled_flow_inverse_mem (S : Submonoid (QMatrix 1))
    (hscale : ∀ c : ℂ, c ≠ 0 → ∀ M ∈ S, c • M ∈ S)
    (f : ℝ → QMatrix 1) (hf0 : f 0 = 1)
    (hfadd : ∀ x y, f (x + y) = f x * f y)
    (a : ℝ) (c : ℂ) (hc : c ≠ 0) (ha : f (-a) ∈ S) :
    (c • f a)⁻¹ ∈ S := by
  have hmul : (c⁻¹ • f (-a)) * (c • f a) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc,
      one_smul, ← hfadd, neg_add_cancel, hf0]
  rw [Matrix.inv_eq_left_inv hmul]
  exact hscale c⁻¹ (inv_ne_zero hc) _ ha

/-- No subgroup hypothesis is used: the original two forward letters and
closed scalar saturation suffice to obtain both inverse matrices. -/
theorem opposing_scaled_flow_inverses (S : Submonoid (QMatrix 1))
    (hS : IsClosed (S : Set (QMatrix 1)))
    (hscale : ∀ c : ℂ, c ≠ 0 → ∀ M ∈ S, c • M ∈ S)
    (f : ℝ → QMatrix 1) (hf : Continuous f) (hf0 : f 0 = 1)
    (hfadd : ∀ x y, f (x + y) = f x * f y)
    (a b : ℝ) (ha : 0 < a) (hb : b < 0)
    (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0)
    (hA : c • f a ∈ S) (hB : d • f b ∈ S) :
    (c • f a)⁻¹ ∈ S ∧ (d • f b)⁻¹ ∈ S := by
  have haS : f a ∈ S := by
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hscale c⁻¹ (inv_ne_zero hc) _ hA
  have hbS : f b ∈ S := by
    simpa only [smul_smul, inv_mul_cancel₀ hd, one_smul] using hscale d⁻¹ (inv_ne_zero hd) _ hB
  obtain ⟨hia, hib⟩ := opposing_flow_inverse_mem S hS f hf hf0 hfadd ha hb haS hbS
  exact ⟨scaled_flow_inverse_mem S hscale f hf0 hfadd a c hc hia,
    scaled_flow_inverse_mem S hscale f hf0 hfadd b d hd hib⟩

/-- Normalize a diagonal pair with a nonzero scalar outside the word. -/
theorem diagonal_eq_scaled_flow (W V : QMatrix 1) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    W * Matrix.diagonal (fun x : Bits 1 => ((if x 0 then b else a : ℝ) : ℂ)) * V =
      (b : ℂ) • diagonalFlow W V (Real.log (a / b)) := by
  have hd : Matrix.diagonal (fun x : Bits 1 => ((if x 0 then b else a : ℝ) : ℂ)) =
      (b : ℂ) • Matrix.diagonal (fun x : Bits 1 => if x 0 then 1 else
        (Real.exp (Real.log (a / b)) : ℂ)) := by
    rw [Real.exp_log (div_pos ha hb), ← Matrix.diagonal_smul]
    congr 1
    funext x
    have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hb
    cases h : x 0 <;> simp [h, smul_eq_mul] <;> field_simp
  rw [hd, Matrix.mul_smul, Matrix.smul_mul]
  rfl

/-- Scalar branches are already reversibly available projectively. -/
theorem scalar_inverse_mem (S : Submonoid (QMatrix 1))
    (hscale : ∀ c : ℂ, c ≠ 0 → ∀ M ∈ S, c • M ∈ S)
    (c : ℂ) (hc : c ≠ 0) : (c • (1 : QMatrix 1))⁻¹ ∈ S := by
  have he : (c⁻¹ • (1 : QMatrix 1)) * (c • 1) = 1 := by
    simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc]
  rw [Matrix.inv_eq_left_inv he]
  exact hscale _ (inv_ne_zero hc) _ S.one_mem

/-- Two positive full-rank complementary outcomes yield both inverse matrices.
The proof consumes only their two actual letters in S, never their formal sum
as a new physical letter. The similarity matrices are not assumed available. -/
theorem complementary_diagonal_inverses (S : Submonoid (QMatrix 1))
    (hS : IsClosed (S : Set (QMatrix 1)))
    (hscale : ∀ c : ℂ, c ≠ 0 → ∀ M ∈ S, c • M ∈ S)
    (W V : QMatrix 1) (hWV : W * V = 1) (hVW : V * W = 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ha1 : a < 1) (hb1 : b < 1)
    (hA : W * Matrix.diagonal (fun x : Bits 1 => ((if x 0 then b else a : ℝ) : ℂ)) * V ∈ S)
    (hB : W * Matrix.diagonal (fun x : Bits 1 => ((if x 0 then 1-b else 1-a : ℝ) : ℂ)) * V ∈ S) :
    (W * Matrix.diagonal (fun x : Bits 1 => ((if x 0 then b else a : ℝ) : ℂ)) * V)⁻¹ ∈ S ∧
    (W * Matrix.diagonal (fun x : Bits 1 => ((if x 0 then 1-b else 1-a : ℝ) : ℂ)) * V)⁻¹ ∈ S := by
  have hca : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  have hcb : (b : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hb
  have hda : ((1-a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (sub_pos.mpr ha1))
  have hdb : ((1-b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (sub_pos.mpr hb1))
  by_cases hab : a = b
  · have hs (c : ℝ) : W * Matrix.diagonal (fun _ : Bits 1 => (c : ℂ)) * V = (c : ℂ) • 1 := by
      have hd : Matrix.diagonal (fun _ : Bits 1 => (c : ℂ)) = (c : ℂ) • 1 := by
        ext y x
        simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hWV]
    simp only [hab, ite_self, hs]
    exact ⟨scalar_inverse_mem S hscale _ hcb, scalar_inverse_mem S hscale _ hdb⟩
  · rw [diagonal_eq_scaled_flow W V a b ha hb] at hA ⊢
    rw [diagonal_eq_scaled_flow W V (1-a) (1-b) (sub_pos.mpr ha1) (sub_pos.mpr hb1)] at hB ⊢
    rcases lt_or_gt_of_ne hab with hab | hab
    · have hl : Real.log (a/b) < 0 := Real.log_neg (div_pos ha hb) ((div_lt_one hb).mpr hab)
      have hr : 0 < Real.log ((1-a)/(1-b)) := Real.log_pos ((one_lt_div (sub_pos.mpr hb1)).mpr (by linarith))
      exact (opposing_scaled_flow_inverses S hS hscale (diagonalFlow W V)
        (diagonalFlow_continuous W V) (diagonalFlow_zero W V hWV) (diagonalFlow_add W V hVW)
        _ _ hr hl _ _ hdb hcb hB hA).symm
    · have hl : 0 < Real.log (a/b) := Real.log_pos ((one_lt_div hb).mpr hab)
      have hr : Real.log ((1-a)/(1-b)) < 0 := Real.log_neg
        (div_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1))
        ((div_lt_one (sub_pos.mpr hb1)).mpr (by linarith))
      exact opposing_scaled_flow_inverses S hS hscale (diagonalFlow W V)
        (diagonalFlow_continuous W V) (diagonalFlow_zero W V hWV) (diagonalFlow_add W V hVW)
        _ _ hl hr _ _ hcb hdb hA hB

end AmplitudeNorm.CoherentControl
