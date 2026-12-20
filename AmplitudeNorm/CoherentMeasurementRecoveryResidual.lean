import AmplitudeNorm.CoherentMeasurementRecoveryFinite

/-! Polynomial-valued homogeneous boundaries. Remaining variables, including
a free input, live in the coefficient ring and are never specialized. -/
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial ProjectiveGrid

variable {σ : Type*}

/-- Evaluate only the current homogeneous pair, preserving all variables σ. -/
def residualBinaryForm (d : ℕ) (c : Fin (d+1) → MvPolynomial σ ℂ)
    (v : ℂ × ℂ) : MvPolynomial σ ℂ :=
  ∑ k, c k * C (v.1 ^ (d-k.val) * v.2 ^ k.val)

/-- Coefficient extraction commutes with specializing just the measured pair. -/
theorem coeff_residualBinaryForm (d : ℕ) (c : Fin (d+1) → MvPolynomial σ ℂ)
    (v : ℂ × ℂ) (a : σ →₀ ℕ) :
    (residualBinaryForm d c v).coeff a = binaryEval d (fun k => (c k).coeff a) v := by
  classical
  simp only [residualBinaryForm, coeff_sum, binaryEval]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_comm (c k), coeff_C_mul]
  ring

/-- A nonzero polynomial coefficient array has a nonzero scalar coefficient
array at some monomial in the remaining variables. -/
theorem exists_nonzero_coefficient_array (d : ℕ)
    (c : Fin (d+1) → MvPolynomial σ ℂ) (hc : c ≠ 0) :
    ∃ a : σ →₀ ℕ, (fun k => (c k).coeff a) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  apply hc
  funext k
  apply MvPolynomial.ext
  intro a
  exact congrFun (h a) k

/-- Only finitely many rays destroy an entire residual polynomial. -/
theorem finite_zero_residual_polynomials (S : Set (ℂ × ℂ))
    (hnz : ∀ v ∈ S, NonzeroRay v)
    (hdist : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → DistinctRays v w)
    (d : ℕ) (c : Fin (d+1) → MvPolynomial σ ℂ) (hc : c ≠ 0) :
    {v ∈ S | residualBinaryForm d c v = 0}.Finite := by
  apply (finite_residual_zeros S hnz hdist d
    (fun a k => (c k).coeff a) (exists_nonzero_coefficient_array d c hc)).subset
  intro v hv
  refine ⟨hv.1, ?_⟩
  intro a
  rw [← coeff_residualBinaryForm, hv.2]
  simp

/-- Simultaneous minor and witness preservation at the polynomial level.
The result asserts nonzero residual polynomials, not nonzero values at a
chosen free input. The same minor is retained on BOTH orthogonal outcomes. -/
theorem select_nonzero_residual_polynomials (S : Set (ℂ × ℂ)) (hS : S.Infinite)
    (hnz : ∀ v ∈ S, NonzeroRay v)
    (hdist : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → DistinctRays v w)
    (ortho : (ℂ × ℂ) → (ℂ × ℂ)) (hinj : Function.Injective ortho)
    (hclosed : ∀ v ∈ S, ortho v ∈ S)
    (d e : ℕ) (minor : Fin (d+1) → MvPolynomial σ ℂ)
    (witness : Fin (e+1) → MvPolynomial σ ℂ)
    (hm : minor ≠ 0) (hw : witness ≠ 0) :
    ∃ v ∈ S, ortho v ∈ S ∧ residualBinaryForm d minor v ≠ 0 ∧
      residualBinaryForm d minor (ortho v) ≠ 0 ∧ residualBinaryForm e witness v ≠ 0 := by
  obtain ⟨v, hv, hov, h0, h1, hW⟩ := exists_pair_avoiding S hS ortho hinj hclosed
    _ _ (finite_zero_residual_polynomials S hnz hdist d minor hm)
    (finite_zero_residual_polynomials S hnz hdist e witness hw)
  exact ⟨v, hv, hov, fun h => h0 ⟨hv, h⟩, fun h => h1 ⟨hov, h⟩,
    fun h => hW ⟨hv, h⟩⟩

end AmplitudeNorm.CoherentMeasurementRecovery
