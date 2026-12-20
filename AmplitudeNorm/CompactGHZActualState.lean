import AmplitudeNorm.CompactGHZActualCoordinates

/-! The GHZ endpoint for an actual available tripartite state. Normalization
is a mathematical rescaling of coordinates, never a scalar gate. -/
noncomputable section
namespace AmplitudeNorm.CompactGHZ
open CircuitTensor CompactUnary

theorem actualMarginal_scalar_of_rank_two {G : Library} (hG : ¬ G.HasUnaryFilter)
    (S : Gadget (DaggerLibrary.library G) 0 3) (hS : S.matrix ≠ 0)
    (p : Fin 3) (hr : (actualMarginal S p).rank = 2) :
    ∃ c : ℝ, 0 < c ∧ actualMarginal S p = (c : ℂ) • 1 := by
  rcases marginal_rigidity_at hG S hS p with h | ⟨c,hc,he⟩
  · have hre : (actualMarginal S p).rank = 1 := by
      rw [actualMarginal, Matrix.rank_submatrix]
      exact h
    omega
  · refine ⟨c,hc,?_⟩
    unfold actualMarginal
    rw [he]
    ext i j
    simp [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      unaryFin.injective.eq_iff]

/-- The three ordinary reduced matrices have the same trace. -/
theorem marginal_traces_equal (s : ThreeTensor) :
    (firstMarginal s).trace = (secondMarginal s).trace ∧
      (firstMarginal s).trace = (thirdMarginal s).trace := by
  constructor <;> simp [firstMarginal, secondMarginal, thirdMarginal,
    Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] <;> ring

/-- Full rank on all three actual ports and original forward no-filter imply
one common strictly positive scalar identity for all three marginals. -/
theorem actual_tripartite_scalar_marginals {G : Library} (hG : ¬ G.HasUnaryFilter)
    (S : Gadget (DaggerLibrary.library G) 0 3)
    (h₁ : (firstFlatten (stateTernaryCoefficients S)).rank = 2)
    (h₂ : (secondFlatten (stateTernaryCoefficients S)).rank = 2)
    (h₃ : (thirdFlatten (stateTernaryCoefficients S)).rank = 2) :
    ∃ c : ℝ, 0 < c ∧
      firstMarginal (actualTensor S) = (c : ℂ) • 1 ∧
      secondMarginal (actualTensor S) = (c : ℂ) • 1 ∧
      thirdMarginal (actualTensor S) = (c : ℂ) • 1 := by
  have hS : S.matrix ≠ 0 := by
    intro hz
    have hf : firstFlatten (stateTernaryCoefficients S) = 0 := by
      ext a b
      simp [firstFlatten, stateTernaryCoefficients, hz]
    rw [hf, Matrix.rank_zero] at h₁
    norm_num at h₁
  obtain ⟨c,hc,he₁⟩ := actualMarginal_scalar_of_rank_two hG S hS 0
    (by rw [actualMarginal_first, firstMarginal_actual_rank]; exact h₁)
  obtain ⟨d,hd,he₂⟩ := actualMarginal_scalar_of_rank_two hG S hS 1
    (by rw [actualMarginal_second, secondMarginal_actual_rank]; exact h₂)
  obtain ⟨e,he,he₃⟩ := actualMarginal_scalar_of_rank_two hG S hS 2
    (by rw [actualMarginal_third, thirdMarginal_actual_rank]; exact h₃)
  rw [actualMarginal_first] at he₁
  rw [actualMarginal_second] at he₂
  rw [actualMarginal_third] at he₃
  obtain ⟨ht₂,ht₃⟩ := marginal_traces_equal (actualTensor S)
  rw [he₁,he₂] at ht₂
  rw [he₁,he₃] at ht₃
  have hcd : c = d := by
    have h := congrArg Complex.re ht₂
    norm_num [Matrix.trace_smul, Matrix.trace_one] at h
    linarith
  have hce : c = e := by
    have h := congrArg Complex.re ht₃
    norm_num [Matrix.trace_smul, Matrix.trace_one] at h
    linarith
  exact ⟨c,hc,he₁,hcd.symm ▸ he₂,hce.symm ▸ he₃⟩

/-- Common positive scalar marginals imply GHZ up to nonzero scalar.
The inverse square root here is only a mathematical coefficient rescaling. -/
theorem locally_unitary_scaled_ghz (s : ThreeTensor) (c : ℝ) (hc : 0 < c)
    (h₁ : firstMarginal s = (c : ℂ) • (1 : QubitMatrix))
    (h₂ : secondMarginal s = (c : ℂ) • (1 : QubitMatrix))
    (h₃ : thirdMarginal s = (c : ℂ) • (1 : QubitMatrix)) :
    ∃ (r : ℂ) (U V W : QubitMatrix), r ≠ 0 ∧
      IsUnitary U ∧ IsUnitary V ∧ IsUnitary W ∧
      localTransform U V W s = scaleTensor r ghz := by
  let r : ℂ := Real.sqrt (2*c)
  have hpos : 0 < 2*c := by positivity
  have hr : r ≠ 0 := by
    dsimp [r]
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hrr : r * (starRingEnd ℂ) r = 2*(c:ℂ) := by
    simp only [r, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
    push_cast
    rfl
  have hscale : (r⁻¹ * (starRingEnd ℂ) (r⁻¹)) * (c:ℂ) = 1/2 := by
    rw [map_inv₀, ← mul_inv, hrr]
    field_simp
  have hn₁ : firstMarginal (scaleTensor r⁻¹ s) = (1/2:ℂ) • (1:QubitMatrix) := by
    rw [firstMarginal_scale, h₁, smul_smul, hscale]
  have hn₂ : secondMarginal (scaleTensor r⁻¹ s) = (1/2:ℂ) • (1:QubitMatrix) := by
    rw [secondMarginal_scale, h₂, smul_smul, hscale]
  have hn₃ : thirdMarginal (scaleTensor r⁻¹ s) = (1/2:ℂ) • (1:QubitMatrix) := by
    rw [thirdMarginal_scale, h₃, smul_smul, hscale]
  obtain ⟨U,V,W,hU,hV,hW,he⟩ := locally_unitary_ghz_of_half_marginals
    (scaleTensor r⁻¹ s) hn₁ hn₂ hn₃
  rw [localTransform_scale] at he
  refine ⟨r,U,V,W,hr,hU,hV,hW,?_⟩
  ext i j k
  have hp := congrFun (congrFun (congrFun he i) j) k
  change localTransform U V W s i j k = r * ghz i j k
  have hh := congrArg (fun z : ℂ => r*z) hp
  simpa [scaleTensor, ← mul_assoc, hr] using hh

/-- An actual tripartite state is GHZ in local mathematical coordinates,
up to a nonzero overall scalar; no normalization gadget is asserted. -/
theorem actual_tripartite_locally_ghz {G : Library} (hG : ¬ G.HasUnaryFilter)
    (S : Gadget (DaggerLibrary.library G) 0 3)
    (h₁ : (firstFlatten (stateTernaryCoefficients S)).rank = 2)
    (h₂ : (secondFlatten (stateTernaryCoefficients S)).rank = 2)
    (h₃ : (thirdFlatten (stateTernaryCoefficients S)).rank = 2) :
    ∃ (r : ℂ) (U V W : QubitMatrix), r ≠ 0 ∧
      IsUnitary U ∧ IsUnitary V ∧ IsUnitary W ∧
      localTransform U V W (actualTensor S) = scaleTensor r ghz := by
  obtain ⟨c,hc,he₁,he₂,he₃⟩ := actual_tripartite_scalar_marginals hG S h₁ h₂ h₃
  exact locally_unitary_scaled_ghz (actualTensor S) c hc he₁ he₂ he₃

/-- Full actual GHZ-resource endpoint under the original coherent compact
hypotheses, five available distinct rays, and an entangling native gate. -/
theorem exists_actual_ghz_resource {G : Library} (hG : ¬ G.HasUnaryFilter)
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence)
    (F : Fin 5 → Gadget (DaggerLibrary.library G) 0 1)
    (hn : ∀ j, ProjectiveGrid.NonzeroRay (rayCoordinates (F j)))
    (hd : Pairwise (fun j k => ProjectiveGrid.DistinctRays (rayCoordinates (F j)) (rayCoordinates (F k))))
    (g : Fin G.gateCount) (hg : ¬ IsProductPreserving (G.matrix g)) :
    ∃ (S : Gadget (DaggerLibrary.library G) 0 3) (r : ℂ) (U V W : QubitMatrix),
      r ≠ 0 ∧ IsUnitary U ∧ IsUnitary V ∧ IsUnitary W ∧
      localTransform U V W (actualTensor S) = scaleTensor r ghz := by
  obtain ⟨S,h₁,h₂,h₃⟩ := exists_actual_tripartite hG hcoh F hn hd g hg
  obtain ⟨r,U,V,W,hr,hU,hV,hW,he⟩ := actual_tripartite_locally_ghz hG S h₁ h₂ h₃
  exact ⟨S,r,U,V,W,hr,hU,hV,hW,he⟩

end AmplitudeNorm.CompactGHZ
