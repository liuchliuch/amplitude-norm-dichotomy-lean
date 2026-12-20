import AmplitudeNorm.CompactRecoveryProjection

/-! The full-rank marginal induction step for actual state rays. The sole
inductive premise concerns strictly fewer wires. The common-frame argument
supplies the plus-ray hypothesis. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer CompactUnary
variable {n : ℕ}

theorem overlap_add_left (a b c : Bits n → ℂ) :
    overlap (a+b) c = overlap a c + overlap b c := by
  simp only [overlap, star_add, add_dotProduct]

theorem normalized_sum_of_half_orthogonal (a b : Bits n → ℂ)
    (ha : ∑ x, Complex.normSq (a x) = 1/2)
    (hb : ∑ x, Complex.normSq (b x) = 1/2) (hab : overlap a b = 0) :
    IsNormalized (a+b) := by
  have hba : overlap b a = 0 := by rw [← overlap_star, hab]; simp
  have he : overlap (a+b) (a+b) = 1 := by
    rw [overlap_add_left, overlap_add_right, overlap_add_right,
      overlap_self_mass, overlap_self_mass, ha, hb, hab, hba]
    norm_num
  rw [overlap_self_mass] at he
  unfold IsNormalized
  exact_mod_cast he

theorem headSlice_rotate_smul (s : Bits (n+1) → ℂ) (d : ℂ) (b : Bool) :
    headSlice (rotateState (d • s)) b = d • headSlice (rotateState s) b := rfl

/-- This is an actual-gadget induction step, not a premise asserting the
stabilizer nature of the two desired slices. The latter are derived using
literal pinning and the actual plus-projection gadget. -/
theorem actual_mixed_induction_step {G : Library} (hG : ¬ G.HasUnaryFilter)
    (ih : ∀ (T : Gadget (DaggerLibrary.library G) 0 n) (c : ℂ),
      IsNormalized (c • fun x => T.matrix x Fin.elim0) →
      IsStabilizerState (c • fun x => T.matrix x Fin.elim0))
    (R : Gadget (DaggerLibrary.library G) 0 1) (z : ℂ) (hz : z ≠ 0)
    (hR : ∀ b : Bits 1, R.matrix b Fin.elim0 = z)
    (S : Gadget (DaggerLibrary.library G) 0 (n+1)) (d : ℂ)
    (hn : IsNormalized (d • fun x => S.matrix x Fin.elim0))
    (hr : (marginalMatrix (fun x => S.matrix x Fin.elim0)).rank ≠ 1) :
    IsStabilizerState (rotateState (d • fun x => S.matrix x Fin.elim0)) := by
  obtain ⟨hm, ho⟩ := normalized_actual_ray_slices hG S d hn hr
  apply stabilizer_of_mixed_slices _ (hm true) ho
  · have he : (Real.sqrt 2 : ℂ) • headSlice (rotateState (d • fun x => S.matrix x Fin.elim0)) false =
        ((Real.sqrt 2 : ℂ) * d) • fun x => (pinFirst (rotateGadget S) false).matrix x Fin.elim0 := by
      rw [headSlice_rotate_smul, smul_smul]
      congr 1
      funext x
      exact (actual_slice_matrix S false x).symm
    rw [he]
    apply ih
    rw [← he]
    exact normalized_sqrt_two _ (hm false)
  · let P := postselectLast S (DaggerLibrary.daggerGadget R)
    have he : headSlice (rotateState (d • fun x => S.matrix x Fin.elim0)) false +
        headSlice (rotateState (d • fun x => S.matrix x Fin.elim0)) true =
        (d / star z) • fun x => P.matrix x Fin.elim0 := by
      funext x
      simp only [headSlice_rotate_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show P.matrix x Fin.elim0 = _ from actual_plus_projection S R z hR x]
      rw [← mul_add, ← mul_assoc, div_mul_cancel₀ _ (star_ne_zero.mpr hz)]
    rw [he]
    apply ih
    rw [← he]
    exact normalized_sum_of_half_orthogonal _ _ (hm false) (hm true) ho

end AmplitudeNorm.CompactRecovery
