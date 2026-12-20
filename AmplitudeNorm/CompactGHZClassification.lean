import AmplitudeNorm.CompactGHZReduction

/-! The unrestricted three-qubit GHZ marginal classification, including
the standard normalized convention of paper lemma `fin:ghz`. All local
unitaries below are mathematical coordinates, not physical gadgets. -/
noncomputable section
namespace AmplitudeNorm.CompactGHZ

def scaleTensor (z : ℂ) (s : ThreeTensor) : ThreeTensor := fun i j k => z * s i j k

theorem firstMarginal_scale (z : ℂ) (s : ThreeTensor) :
    firstMarginal (scaleTensor z s) = (z * (starRingEnd ℂ) z) • firstMarginal s := by
  ext i l
  simp [firstMarginal, scaleTensor, Matrix.smul_apply, Fin.sum_univ_two]
  ring

theorem secondMarginal_scale (z : ℂ) (s : ThreeTensor) :
    secondMarginal (scaleTensor z s) = (z * (starRingEnd ℂ) z) • secondMarginal s := by
  ext i l
  simp [secondMarginal, scaleTensor, Matrix.smul_apply, Fin.sum_univ_two]
  ring

theorem thirdMarginal_scale (z : ℂ) (s : ThreeTensor) :
    thirdMarginal (scaleTensor z s) = (z * (starRingEnd ℂ) z) • thirdMarginal s := by
  ext i l
  simp [thirdMarginal, scaleTensor, Matrix.smul_apply, Fin.sum_univ_two]
  ring

theorem localTransform_scale (z : ℂ) (U V W : QubitMatrix) (s : ThreeTensor) :
    localTransform U V W (scaleTensor z s) = scaleTensor z (localTransform U V W s) := by
  ext i j k
  simp [localTransform, actFirst, actSecond, actThird, scaleTensor, Fin.sum_univ_two]
  ring

/-- The normalized GHZ coefficient tensor. -/
def ghz : ThreeTensor := fun i j k => normalForm 0 0 1 i j k / (Real.sqrt 2 : ℂ)

/-- Paper lemma `fin:ghz`: arbitrary pure three-qubit coefficients with
all three one-qubit marginals I/2 are locally unitarily equivalent to
(|000⟩+|111⟩)/√2. The marginal hypotheses already imply normalization. -/
theorem locally_unitary_ghz_of_half_marginals (s : ThreeTensor)
    (h₁ : firstMarginal s = (1/2 : ℂ) • (1 : QubitMatrix))
    (h₂ : secondMarginal s = (1/2 : ℂ) • (1 : QubitMatrix))
    (h₃ : thirdMarginal s = (1/2 : ℂ) • (1 : QubitMatrix)) :
    ∃ U V W : QubitMatrix, IsUnitary U ∧ IsUnitary V ∧ IsUnitary W ∧
      localTransform U V W s = ghz := by
  let r : ℂ := Real.sqrt 2
  have hr : r ≠ 0 := by
    dsimp [r]
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have hrr : r * (starRingEnd ℂ) r = 2 := by
    simp only [r, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rfl
  have hb : Balanced (scaleTensor r s) := by
    constructor
    · rw [firstMarginal_scale, h₁, hrr, smul_smul]
      norm_num
    constructor
    · rw [secondMarginal_scale, h₂, hrr, smul_smul]
      norm_num
    · rw [thirdMarginal_scale, h₃, hrr, smul_smul]
      norm_num
  obtain ⟨U,V,W,hU,hV,hW,h⟩ := balanced_locally_unitary_ghz (scaleTensor r s) hb
  refine ⟨U,V,W,hU,hV,hW,?_⟩
  rw [localTransform_scale] at h
  ext i j k
  have hp := congrFun (congrFun (congrFun h i) j) k
  apply (eq_div_iff hr).2
  simpa [scaleTensor, mul_comm] using hp

end AmplitudeNorm.CompactGHZ
