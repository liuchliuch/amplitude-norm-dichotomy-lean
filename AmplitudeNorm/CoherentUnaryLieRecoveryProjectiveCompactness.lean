import AmplitudeNorm.CoherentUnaryLieRecoveryPencilAccumulation

/-! Compactness of normalized two-coordinate representatives, never of a
one-point set given an incorrect discrete affine-chart topology. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume
open scoped Topology

/-- Collinearity through a nonzero homogeneous representative is transitive. -/
theorem homogeneous_collinear_transitive {s t r : Fin 2 → ℂ} (hr : r ≠ 0)
    (hs : s 0 * r 1 = r 0 * s 1) (ht : t 0 * r 1 = r 0 * t 1) :
    s 0 * t 1 = t 0 * s 1 := by
  by_cases hr0 : r 0 = 0
  · have hr1 : r 1 ≠ 0 := by
      intro h1
      apply hr
      ext i; fin_cases i <;> simp [hr0,h1]
    have hs0 : s 0 = 0 := (mul_eq_zero.mp (by simpa [hr0] using hs)).resolve_right hr1
    have ht0 : t 0 = 0 := (mul_eq_zero.mp (by simpa [hr0] using ht)).resolve_right hr1
    simp [hs0,ht0]
  · apply mul_left_cancel₀ hr0
    linear_combination t 0 * hs - s 0 * ht

/-- An infinite sequence of pairwise distinct projective rays, represented on
the ordinary vector unit sphere, has a nonzero convergent subsequence whose
members are all projectively different from its limit. -/
theorem projective_sphere_subsequence (s : ℕ → Fin 2 → ℂ)
    (hnorm : ∀ n, ‖s n‖ = 1)
    (hdistinct : Pairwise (fun m n => s m 0 * s n 1 ≠ s n 0 * s m 1)) :
    ∃ r : Fin 2 → ℂ, r ≠ 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (s ∘ φ) Filter.atTop (𝓝 r) ∧
      ∀ n, s (φ n) 0 * r 1 ≠ r 0 * s (φ n) 1 := by
  have hm : ∀ n, s n ∈ Metric.sphere (0 : Fin 2 → ℂ) 1 := by
    intro n; simpa using hnorm n
  obtain ⟨r,hr,φ,hφ,hlim⟩ := (isCompact_sphere (0 : Fin 2 → ℂ) 1).tendsto_subseq hm
  have hrnorm : ‖r‖ = 1 := by simpa using hr
  have hr0 : r ≠ 0 := by intro hz; simp [hz] at hrnorm
  refine ⟨r,hr0,?_⟩
  by_cases hex : ∃ n, s (φ n) 0 * r 1 = r 0 * s (φ n) 1
  · obtain ⟨n₀,hn₀⟩ := hex
    refine ⟨fun n => φ (n + (n₀ + 1)), ?_, ?_, ?_⟩
    · intro a b hab; apply hφ; omega
    · simpa [Function.comp_def] using hlim.comp (Filter.tendsto_add_atTop_nat (n₀ + 1))
    · intro n hn
      have hne : φ (n + (n₀ + 1)) ≠ φ n₀ := hφ.injective.ne (by omega)
      exact hdistinct hne (homogeneous_collinear_transitive hr0 hn hn₀)
  · push_neg at hex
    exact ⟨φ,hφ,hlim,hex⟩

/-- Invertible linear actions preserve projective distinctions in homogeneous
coordinates. This permits moving an accumulation point before choosing a chart. -/
theorem wedge_mulVec (U : UnaryMatrix) (s t : Fin 2 → ℂ) :
    (U *ᵥ s) 0 * (U *ᵥ t) 1 - (U *ᵥ t) 0 * (U *ᵥ s) 1 =
      U.det * (s 0 * t 1 - t 0 * s 1) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem projective_distinct_mulVec (U : UnaryMatrixˣ) {s t : Fin 2 → ℂ}
    (h : s 0 * t 1 ≠ t 0 * s 1) :
    ((U : UnaryMatrix) *ᵥ s) 0 * ((U : UnaryMatrix) *ᵥ t) 1 ≠
      ((U : UnaryMatrix) *ᵥ t) 0 * ((U : UnaryMatrix) *ᵥ s) 1 := by
  apply sub_ne_zero.mp
  rw [wedge_mulVec]
  exact mul_ne_zero
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit)) (sub_ne_zero.mpr h)

/-- A chosen invertible orbit move preserves convergence and projective
separation from the limit. Choosing the orbit move itself remains a group-action
problem, not a compactness assumption. -/
theorem moved_projective_sequence (U : UnaryMatrixˣ) (s : ℕ → Fin 2 → ℂ)
    {r : Fin 2 → ℂ} (hlim : Filter.Tendsto s Filter.atTop (𝓝 r))
    (hsep : ∀ n, s n 0 * r 1 ≠ r 0 * s n 1) :
    Filter.Tendsto (fun n => (U : UnaryMatrix) *ᵥ s n) Filter.atTop
      (𝓝 ((U : UnaryMatrix) *ᵥ r)) ∧
      ∀ n, ((U : UnaryMatrix) *ᵥ s n) 0 * ((U : UnaryMatrix) *ᵥ r) 1 ≠
        ((U : UnaryMatrix) *ᵥ r) 0 * ((U : UnaryMatrix) *ᵥ s n) 1 := by
  refine ⟨?_,fun n => projective_distinct_mulVec U (hsep n)⟩
  have hc : Continuous (fun v : Fin 2 → ℂ => (U : UnaryMatrix) *ᵥ v) := by fun_prop
  exact hc.continuousAt.tendsto.comp hlim

end AmplitudeNorm.CoherentUnaryLieRecovery
