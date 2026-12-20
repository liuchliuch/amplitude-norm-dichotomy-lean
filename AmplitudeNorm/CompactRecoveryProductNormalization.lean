import AmplitudeNorm.CompactRecoveryPermutation

/-! Normalization of actual product rays with exact global scalar retention. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer CompactUnary CircuitTensor
variable {m n : ℕ}

def stateMass (v : Bits n → ℂ) : ℝ := ∑ x, Complex.normSq (v x)

theorem stateMass_smul (c : ℂ) (v : Bits n → ℂ) :
    stateMass (c • v) = Complex.normSq c * stateMass v := by
  simp only [stateMass, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

theorem stateMass_tensor (v : Bits m → ℂ) (w : Bits n → ℂ) :
    stateMass (stateTensor v w) = stateMass v * stateMass w := by
  unfold stateMass
  rw [← (joinEquiv m n).sum_comp, Fintype.sum_prod_type]
  simp only [joinEquiv, Equiv.coe_fn_mk, stateTensor, join_left, join_right, Complex.normSq_mul]
  rw [← Finset.sum_mul_sum]

theorem stateMass_pos (v : Bits n → ℂ) (hv : v ≠ 0) : 0 < stateMass v := by
  have hex : ∃ x, v x ≠ 0 := by
    by_contra! h
    apply hv
    funext x
    exact h x
  obtain ⟨x,hx⟩ := hex
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨x, Finset.mem_univ _, Complex.normSq_pos.mpr hx⟩

theorem exists_normalized_scale (v : Bits n → ℂ) (hv : v ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ IsNormalized (a • v) := by
  have hm := stateMass_pos v hv
  have hs : Real.sqrt (stateMass v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm)
  let a : ℂ := ((Real.sqrt (stateMass v))⁻¹ : ℝ)
  have ha : a ≠ 0 := by dsimp [a]; exact_mod_cast inv_ne_zero hs
  refine ⟨a, ha, ?_⟩
  change stateMass (a • v) = 1
  rw [stateMass_smul]
  dsimp [a]
  rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt hm.le, inv_mul_cancel₀ (ne_of_gt hm)]

theorem stateTensor_smul (a b : ℂ) (v : Bits m → ℂ) (w : Bits n → ℂ) :
    stateTensor (a • v) (b • w) = (a*b) • stateTensor v w := by
  funext x
  simp only [stateTensor, Pi.smul_apply, smul_eq_mul]
  ring

/-- Choose independently normalized factors while retaining the exact
phase and magnitude of the original product coefficient. -/
theorem normalized_product_scales (v : Bits m → ℂ) (w : Bits n → ℂ)
    (hv : v ≠ 0) (k : ℂ) (hn : IsNormalized (k • stateTensor v w)) :
    ∃ a b : ℂ, a*b = k ∧ IsNormalized (a • v) ∧ IsNormalized (b • w) := by
  obtain ⟨a,ha,hav⟩ := exists_normalized_scale v hv
  let b := k / a
  have hab : a*b = k := by dsimp [b]; exact mul_div_cancel₀ _ ha
  have he : stateTensor (a • v) (b • w) = k • stateTensor v w := by
    rw [stateTensor_smul, hab]
  refine ⟨a,b,hab,hav,?_⟩
  have hn' : stateMass (stateTensor (a • v) (b • w)) = 1 := by rw [he]; exact hn
  rw [stateMass_tensor, show stateMass (a • v) = 1 from hav, one_mul] at hn'
  exact hn'

end AmplitudeNorm.CompactRecovery
