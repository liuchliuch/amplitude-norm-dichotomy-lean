import AmplitudeNorm.CompactResumeStabilizerSuperposition

/-! The normalized stabilizer-superposition theorem, with the original
orthogonality hypotheses and exact relative phase. No code-space assumption
or Clifford-orbit characterization is added. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer
variable {n : ℕ}

theorem overlap_self (a : Bits n → ℂ) (ha : IsNormalized a) : overlap a a = 1 := by
  unfold overlap dotProduct
  have he : (∑ x, star (a x) * a x) = ((∑ x, Complex.normSq (a x) : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro x hx
    exact Complex.normSq_eq_conj_mul_self.symm
  simp only [Pi.star_apply, he]
  change ((∑ x, Complex.normSq (a x) : ℝ) : ℂ) = 1
  change (∑ x, Complex.normSq (a x)) = 1 at ha
  rw [ha, Complex.ofReal_one]

theorem overlap_smul_right (a b : Bits n → ℂ) (z : ℂ) :
    overlap a (z • b) = z * overlap a b := by
  simp only [overlap, dotProduct_smul, smul_eq_mul]

theorem overlap_add_right (a b c : Bits n → ℂ) :
    overlap a (b+c) = overlap a b + overlap a c := by
  exact dotProduct_add _ _ _

theorem normalized_scaled_join (a b : Bits n → ℂ) (ha : IsNormalized a)
    (hb : IsNormalized b) (r : ℝ) (hr : r*r = 1/2) :
    IsNormalized ((r : ℂ) • joinState a b) := by
  unfold IsNormalized
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
  rw [← Finset.mul_sum]
  have hs : (∑ x : Bits (n+1), Complex.normSq (joinState a b x)) = 2 := by
    rw [← Equiv.sum_comp splitHead.symm, Fintype.sum_prod_type]
    change (∑ c : Bool, ∑ x : Bits n, Complex.normSq (joinState a b (Fin.cons c x))) = 2
    simp only [Fintype.sum_bool, joinState_cons, ite_true, Bool.false_eq_true, ite_false]
    change (∑ x, Complex.normSq (b x)) + (∑ x, Complex.normSq (a x)) = 2
    rw [ha, hb]; norm_num
  rw [hs]
  nlinarith

/-- A square-root-free formulation of the paper's stabilizer superposition
lemma. The scalar is real, and its square is exactly one half. -/
theorem stabilizer_superposition (a b : Bits n → ℂ)
    (ha : IsStabilizerState a) (hb : IsNormalized b)
    (hab : overlap a b = 0) (r : ℝ) (hr : r*r = 1/2)
    (hc : IsStabilizerState ((r : ℂ) • (a+b))) :
    IsStabilizerState ((r : ℂ) • joinState a b) := by
  have hor : overlap a ((r : ℂ) • (a+b)) = (r : ℂ) := by
    rw [overlap_smul_right, overlap_add_right, overlap_self a ha.1, hab]
    simp
  have ho : Complex.normSq (overlap a ((r : ℂ) • (a+b))) = 1/2 := by
    rw [hor, Complex.normSq_ofReal]
    nlinarith
  have hrev : overlap ((r : ℂ) • (a+b)) a = (r : ℂ) := by
    rw [← overlap_star, hor]
    simp
  have hrc : (r : ℂ) * (r : ℂ) = 1/2 := by
    rw [← Complex.ofReal_mul, hr]
    norm_num
  have he : halfOverlapCompanion a ((r : ℂ) • (a+b)) = b := by
    rw [halfOverlapCompanion, hrev, smul_smul]
    have hs : 2 * (r : ℂ) * (r : ℂ) = 1 := by linear_combination 2 * hrc
    rw [hs, one_smul, add_sub_cancel_left]
  obtain ⟨S, hS, hfix⟩ := half_overlap_superposition_group a ((r : ℂ) • (a+b)) ha hc ho
  rw [he] at hfix
  refine ⟨normalized_scaled_join a b ha.1 hb r hr, S, hS, ?_⟩
  intro P hP
  rw [Matrix.mulVec_smul, hfix P hP]

/-- The literal positive-square-root normalization used in the paper. -/
theorem stabilizer_superposition_sqrt (a b : Bits n → ℂ)
    (ha : IsStabilizerState a) (hb : IsNormalized b) (hab : overlap a b = 0)
    (hc : IsStabilizerState (((Real.sqrt 2)⁻¹ : ℂ) • (a+b))) :
    IsStabilizerState (((Real.sqrt 2)⁻¹ : ℂ) • joinState a b) := by
  have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1/2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simpa only [Complex.ofReal_inv] using
    stabilizer_superposition a b ha hb hab (Real.sqrt 2)⁻¹ hr (by simpa only [Complex.ofReal_inv] using hc)

end AmplitudeNorm.CompactRecovery
