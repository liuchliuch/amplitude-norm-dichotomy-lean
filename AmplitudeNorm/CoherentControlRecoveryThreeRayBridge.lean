import AmplitudeNorm.CoherentControlRecoveryOrderedPositions

/-! The three-ray frame in the finite-Q restriction is derived from the
original filter/coherence assumptions, rather than retained as an extra premise. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentControl CompactUnary

/-- The two computational rays have literal forward orthogonal partners. -/
theorem computationalUnaryState_orthogonal (G : Library) (b : Bool) :
    OrthogonalClosureState G (computationalUnaryState b) := by
  have hn (b : Bool) : computationalUnaryState b ≠ 0 := by
    intro hz
    have he := congrArg (fun v : UnaryState => v (fun _ => b) Fin.elim0) hz
    simpa [computationalUnaryState] using he
  refine ⟨computationalUnaryState_available G b, hn b, computationalUnaryState (!b),
    computationalUnaryState_available G (!b), hn (!b), ?_⟩
  ext x y
  cases b <;> simp [Matrix.mul_apply, unary_sum, Matrix.conjTranspose_apply,
    computationalUnaryState]

/-- A genuine three-ray orthogonal frame follows from filter and coherence. -/
theorem coherent_three_orthogonal_rays {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence) :
    ∃ v : Fin 3 → UnaryState,
      (∀ i, OrthogonalClosureState G (v i)) ∧
      Pairwise (fun i j => ProjectiveGrid.DistinctRays (coordinates (v i)) (coordinates (v j))) := by
  obtain ⟨q,hq,hqn,hqz⟩ := coherent_orthogonal_ray_outside_computational hfilter hcoh
  obtain ⟨v,hv,rfl⟩ := hq
  have h0 : (coordinates v).1 ≠ 0 := by
    intro hz
    exact hqn (by simp [ProjectiveGrid.chart,hz])
  have h1 : (coordinates v).2 ≠ 0 := by
    intro hz
    exact hqz (by simp [ProjectiveGrid.chart,h0,hz])
  refine ⟨![computationalUnaryState false, computationalUnaryState true, v], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact computationalUnaryState_orthogonal G false
    · exact computationalUnaryState_orthogonal G true
    · exact hv
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change (1 : ℂ) * 1 ≠ 0 * 0
      norm_num
    · change (1 : ℂ) * (coordinates v).2 ≠ (coordinates v).1 * 0
      simpa only [one_mul,mul_zero] using h1
    · change (0 : ℂ) * 0 ≠ 1 * 1
      norm_num
    · exact (hij rfl).elim
    · change (0 : ℂ) * (coordinates v).2 ≠ (coordinates v).1 * 1
      simpa only [zero_mul,mul_one] using Ne.symm h0
    · change (coordinates v).1 * 0 ≠ (1 : ℂ) * (coordinates v).2
      simpa only [mul_zero,one_mul] using Ne.symm h1
    · change (coordinates v).1 * 1 ≠ (0 : ℂ) * (coordinates v).2
      simpa only [mul_one,zero_mul] using h0
    · exact (hij rfl).elim

/-- The nilpotent transition restriction now has only the original branch
premises and the finite-Q case assumption; the frame and physical grid are
both theorems. -/
theorem coherent_finiteQ_transition_nilpotent_line {G : Library} {n : ℕ}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (hf : (orthogonalRaySet G).Finite)
    (U : QMatrix (n+1)) (hU : U * U.conjTranspose = 1)
    (hu : U ∈ rectangularClosure G (n+1) (n+1)) :
    (∀ B : Matrix (Bits n) (Bits n) ℂ, transitionFamily (lastWireMatrix U) B = 0) ∨
      ∃ A : Matrix Bool Bool ℂ, A ≠ 0 ∧ A*A = 0 ∧
        ∀ B : Matrix (Bits n) (Bits n) ℂ,
          ∃ c : ℂ, transitionFamily (lastWireMatrix U) B = c • A := by
  obtain ⟨v,hv,hd⟩ := coherent_three_orthogonal_rays hfilter hcoh
  exact coherent_transition_nilpotent_line hfilter hcoh hf v hv hd U hU hu

end AmplitudeNorm.CoherentControlRecovery
