import AmplitudeNorm.CompactRecoverySuperposition

/-! Coordinate reconstruction for the maximally mixed marginal induction
branch, with explicit slice norm and orthogonality hypotheses. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer
variable {n : ℕ}

def headSlice (s : Bits (n+1) → ℂ) (b : Bool) : Bits n → ℂ :=
  fun x => s (Fin.cons b x)

theorem join_headSlice (s : Bits (n+1) → ℂ) :
    joinState (headSlice s false) (headSlice s true) = s := by
  funext x
  rw [← Fin.cons_self_tail x]
  cases h : x 0 <;> simp [headSlice, joinState_cons]

theorem join_smul (a b : Bits n → ℂ) (z : ℂ) :
    joinState (z • a) (z • b) = z • joinState a b := by
  funext x
  simp only [joinState, Pi.smul_apply, smul_eq_mul]
  split <;> rfl

theorem normalized_sqrt_two (a : Bits n → ℂ)
    (ha : ∑ x, Complex.normSq (a x) = 1/2) :
    IsNormalized ((Real.sqrt 2 : ℂ) • a) := by
  unfold IsNormalized
  simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
  rw [← Finset.mul_sum, Real.mul_self_sqrt (by norm_num), ha]
  norm_num

theorem overlap_smul_left (a b : Bits n → ℂ) (z : ℂ) :
    overlap (z • a) b = star z * overlap a b := by
  simp only [overlap, star_smul, smul_dotProduct, smul_eq_mul]

/-- A state with maximally mixed first marginal is stabilizer once its
normalized zero slice and plus projection have been proved stabilizer.
These are precisely the two lower-arity induction obligations in the paper. -/
theorem stabilizer_of_mixed_slices (s : Bits (n+1) → ℂ)
    (hb : ∑ x, Complex.normSq (headSlice s true x) = 1/2)
    (hab : overlap (headSlice s false) (headSlice s true) = 0)
    (ha : IsStabilizerState ((Real.sqrt 2 : ℂ) • headSlice s false))
    (hc : IsStabilizerState (headSlice s false + headSlice s true)) :
    IsStabilizerState s := by
  let t : ℂ := Real.sqrt 2
  have ht : t ≠ 0 := by
    dsimp [t]
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  have hc' : IsStabilizerState (t⁻¹ • (t • headSlice s false + t • headSlice s true)) := by
    rw [← smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul]
    exact hc
  have hab' : overlap (t • headSlice s false) (t • headSlice s true) = 0 := by
    rw [overlap_smul_left, overlap_smul_right, hab]
    simp
  have h := stabilizer_superposition_sqrt (t • headSlice s false)
    (t • headSlice s true) ha (normalized_sqrt_two _ hb) hab' hc'
  change IsStabilizerState (t⁻¹ • joinState (t • headSlice s false) (t • headSlice s true)) at h
  rw [join_smul, smul_smul, inv_mul_cancel₀ ht, one_smul, join_headSlice] at h
  exact h

end AmplitudeNorm.CompactRecovery
