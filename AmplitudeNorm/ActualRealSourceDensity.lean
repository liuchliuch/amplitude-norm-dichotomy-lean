import AmplitudeNorm.RealSourceGlobalDensity
import AmplitudeNorm.PhysicalSectorInversion

namespace AmplitudeNorm.ActualRealSourceDensity
open Matrix ActualSectorCompilerSource RealProjectiveSource PhysicalRestrictionClosure
open scoped Matrix.Norms.L2Operator MatrixGroups
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem saturated_closure_smul (A : Set (Matrix ι ι ℂ)) (c : ℂ) (hc : c ≠ 0)
    {M : Matrix ι ι ℂ} (hM : M ∈ closure (scalarSaturation A)) :
    c • M ∈ closure (scalarSaturation A) := by
  have h := image_closure_subset_closure_image (continuous_const_smul c)
    (Set.mem_image_of_mem (fun N : Matrix ι ι ℂ => c • N) hM)
  apply closure_mono ?_ h
  rintro N ⟨M,⟨B,hB,z,hz,rfl⟩,rfl⟩
  exact ⟨B,hB,c*z,mul_ne_zero hc hz,smul_smul c z B⟩

/-- Real projective density is derived for an actual algebraic source monoid.
The local inverse and normalization premises are discharged by the preceding
analytic theorems, not retained as compiler assumptions. -/
theorem density_of_real_branch (hcard : 3 ≤ Fintype.card ι)
    (A S : Submonoid (Matrix ι ι ℂ))
    (hA : ∀ M ∈ A, ∀ i j, IsAlgebraic ℚ (M i j))
    (hS : IsClosed (S : Set (Matrix ι ι ℂ)))
    (hclosure : (S : Set (Matrix ι ι ℂ)) = closure (scalarSaturation (A : Set (Matrix ι ι ℂ))))
    (hSL : (RealComplexControlIntegration.realSLtoComplexGL (ι := ι)).range ≤ reversibleCore S)
    (hreal : ∀ w : GL ι ℂ, w ∈ reversibleCore S →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, (c*(w : Matrix ι ι ℂ) i j).im = 0) :
    ∀ Q : SpecialLinearGroup ι ℝ, Q.toPGL ∈
      closure (ProjGenLinGroup.mk '' (realUnits A : Set (GL ι ℝ))) := by
  have hsmul : ∀ c : ℂ, c ≠ 0 → ∀ M ∈ S, c • M ∈ S := by
    intro c hc M hM
    change c • M ∈ (S : Set (Matrix ι ι ℂ))
    rw [hclosure]
    apply saturated_closure_smul _ c hc
    exact hclosure ▸ hM
  obtain ⟨ε,hε,hinv⟩ := DeterminantNormalization.inverse_near_one_of_card hcard S hS hsmul
    (fun g => (hSL (by exact ⟨g,rfl⟩)).1)
  obtain ⟨δ,hδ,hnear⟩ := PhysicalSectorInversion.matrix_near_group S (reversibleCore S) ε hε
    (fun w hw hn => ⟨hw,hinv w hw hn⟩)
  let V : Set (Matrix ι ι ℂ) := {M | ‖M-1‖ < δ}
  have hV : IsOpen V := isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const
  have h1 : (1 : Matrix ι ι ℂ) ∈ V := by simpa [V] using hδ
  apply RealSourceGlobalDensity.full_projective_density A hA V hV h1
  · intro M hMV hM
    have hMS : M ∈ S := by
      change M ∈ (S : Set (Matrix ι ι ℂ))
      rw [hclosure]
      exact subset_closure hM
    obtain ⟨w,hw,hwH⟩ := hnear M hMS hMV
    simpa only [hw] using hreal w hwH
  · intro Q
    have h := (hSL (by exact ⟨Q,rfl⟩)).1
    change (Q : Matrix ι ι ℝ).map Complex.ofReal ∈ (S : Set (Matrix ι ι ℂ)) at h
    exact hclosure ▸ h

end AmplitudeNorm.ActualRealSourceDensity
