import AmplitudeNorm.CoherentRealFrameRecoveryOrbit

/-! Off-circle exclusion from an actual locally reversible nonconstant pencil.
The pencil may be based at any point of the available open orbit. -/
noncomputable section
namespace AmplitudeNorm.CoherentRealFrameRecovery
open Matrix CoherentUnaryLieResume
open scoped Topology

/-- A nonconstant affine pencil cannot lie in the real projective locus on any
nonempty open complex parameter domain, even outside finitely many exceptions. -/
theorem no_open_real_group_pencil
    (H : Subgroup UnaryMatrixˣ) (hH : IsClosed (H : Set UnaryMatrixˣ))
    (hSL : (RealComplexControlIntegration.realSLtoComplexGL (ι := Fin 2)).range ≤ H)
    (hnot : ¬ (Matrix.SpecialLinearGroup.toGL :
      SpecialLinearGroup (Fin 2) ℂ →* UnaryMatrixˣ).range ≤ H)
    (A B : UnaryMatrix)
    (hind : ∀ a b : ℂ, a • A+b • B=0 → a=0 ∧ b=0)
    (s E : Set ℂ) (hs : IsOpen s) (hne : s.Nonempty) (hE : E.Finite)
    (hmem : ∀ z∈s, z∉E → ∃ g : UnaryMatrixˣ, g∈H ∧ (g : UnaryMatrix)=A+z • B) :
    False := by
  have hd : Dense (Set.univ \ E) := dense_univ.sdiff_finite hE
  obtain ⟨z,hzs,hze⟩ : ∃ z, z∈s ∧ z∉E := by
    obtain ⟨z,hz,hzs⟩ := hd.inter_open_nonempty s hs hne
    exact ⟨z,hz,hzs.2⟩
  obtain ⟨g,hg,hge⟩ := hmem z hzs hze
  let F : Set ℂ := (fun t : ℂ => z+t) ⁻¹' E
  have hF : F.Finite := hE.preimage (fun x _ y _ h => add_left_cancel h)
  have ht : Filter.Tendsto (fun t : ℂ => z+t) (𝓝 0) (𝓝 z) := by
    have hc : ContinuousAt (fun t : ℂ => z+t) 0 := by fun_prop
    simpa only [add_zero] using hc.tendsto
  have hlocal : ∀ᶠ t : ℂ in 𝓝 0, t∉F → ∃ u : UnaryMatrixˣ,
      u∈H ∧ (u : UnaryMatrix)=(g : UnaryMatrix)+t • B := by
    filter_upwards [ht.eventually (hs.mem_nhds hzs)] with t ht
    intro he
    obtain ⟨u,hu,hue⟩ := hmem (z+t) ht he
    refine ⟨u,hu,?_⟩
    rw [hue,hge]
    module
  obtain ⟨c,hc⟩ := pencil_proportional_of_real_group_local H hH hSL hnot g B F hF hlocal
  have he : (-c) • A+(1-c*z) • B=0 := by
    rw [hge] at hc
    linear_combination (norm := module) hc
  obtain ⟨h0,h1⟩ := hind (-c) (1-c*z) he
  have hc0 : c=0 := neg_eq_zero.mp h0
  simp [hc0] at h1

/-- The explicit nonreal orbit and a generic reversible pencil exclude every
nonreal affine preparable ray. The exact remaining physical field is hmem:
coefficient values are actual group elements away from finitely many rays. -/
theorem nonreal_affine_excluded_by_pencil
    (R : Set (Fin 2 → ℂ))
    (hscale : ∀ v∈R, ∀ c : ℂ, c≠0 → c • v∈R)
    (haction : ∀ g : SpecialLinearGroup (Fin 2) ℝ, ∀ v∈R,
      ((g : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).mulVec v∈R)
    (H : Subgroup UnaryMatrixˣ) (hH : IsClosed (H : Set UnaryMatrixˣ))
    (hSL : (RealComplexControlIntegration.realSLtoComplexGL (ι := Fin 2)).range ≤ H)
    (hnot : ¬ (Matrix.SpecialLinearGroup.toGL :
      SpecialLinearGroup (Fin 2) ℂ →* UnaryMatrixˣ).range ≤ H)
    (A B : UnaryMatrix)
    (hind : ∀ a b : ℂ, a • A+b • B=0 → a=0 ∧ b=0)
    (E : Set ℂ) (hE : E.Finite)
    (hmem : ∀ z : ℂ, ![1,z]∈R → z∉E →
      ∃ g : UnaryMatrixˣ, g∈H ∧ (g : UnaryMatrix)=A+z • B)
    (z : ℂ) (hz : ![1,z]∈R) : z.im=0 := by
  by_contra hnonreal
  have hopen := nonreal_ray_local_availability R hscale haction z hnonreal hz
  obtain ⟨s,hsub,hso,hsz⟩ := mem_nhds_iff.mp hopen
  exact no_open_real_group_pencil H hH hSL hnot A B hind s E hso ⟨z,hsz⟩ hE
    (fun w hw => hmem w (hsub hw))

end AmplitudeNorm.CoherentRealFrameRecovery
