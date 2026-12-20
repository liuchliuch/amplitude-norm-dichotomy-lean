import AmplitudeNorm.CoherentRealFrameRecoveryPencil
import AmplitudeNorm.CoherentRealFrameRecoverySlices

/-! Closedness of the real projective cone removes generic zero-coordinate
exceptions without choosing continuous phases. -/
noncomputable section
namespace AmplitudeNorm.CoherentRealFrameRecovery
open Matrix CoherentUnaryLieResume
open scoped BigOperators Topology

/-- The conjugate wedges characterize the real projective cone, including zero. -/
theorem projectivelyRealVector_iff_wedges {ι : Type*} (v : ι → ℂ) :
    ProjectivelyRealVector v ↔ ∀ i j, v i * star (v j) - v j * star (v i) = 0 := by
  constructor
  · exact fun h => conjugate_wedge_zero h
  · intro h
    by_cases hz : v = 0
    · exact ⟨1, one_ne_zero, by simp [hz]⟩
    obtain ⟨k,hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hz (funext hh)
    refine ⟨(v k)⁻¹, inv_ne_zero hk, ?_⟩
    intro i
    have he : star ((v k)⁻¹ * v i) = (v k)⁻¹ * v i := by
      have hs : star (v k) ≠ 0 := star_ne_zero.mpr hk
      have hw := sub_eq_zero.mp (h i k)
      simp only [star_mul, star_inv₀]
      field_simp
      simpa [mul_comm] using hw.symm
    have hh := congrArg Complex.im he
    simp only [Complex.star_def, Complex.conj_im] at hh
    linarith

/-- No continuity of a chosen global phase is needed. -/
theorem isClosed_projectivelyRealVector (ι : Type*) :
    IsClosed {v : ι → ℂ | ProjectivelyRealVector v} := by
  simp_rw [projectivelyRealVector_iff_wedges, Set.ofPred_forall]
  exact isClosed_iInter (fun i => isClosed_iInter (fun j =>
    isClosed_eq (by fun_prop) continuous_const))

/-- Continuity upgrades generic reality to reality everywhere on a dense domain. -/
theorem real_images_of_dense {X ι : Type*} [TopologicalSpace X]
    (f : X → (ι → ℂ)) (hf : Continuous f) {s : Set X} (hs : Dense s)
    (hr : ∀ x ∈ s, ProjectivelyRealVector (f x)) :
    ∀ x, ProjectivelyRealVector (f x) := by
  intro x
  have hc : IsClosed {x | ProjectivelyRealVector (f x)} :=
    (isClosed_projectivelyRealVector ι).preimage hf
  exact (closure_minimal hr hc) (hs x)

/-- Matrix rigidity from a dense real product grid of full-support outputs
whose pinned unary slices are real. This discharges generic exceptional outputs
without claiming that every output coefficient is always nonzero. -/
theorem projectively_real_of_dense_unary_slices {n : ℕ} (U : QMatrix n)
    (hU : U * U.conjTranspose = 1)
    (s : Set (Fin n → Bool → ℝ)) (hs : Dense s)
    (hn : ∀ f ∈ s, ∀ x, U.mulVec (fun y => ∏ i, (f i (y i) : ℂ)) x ≠ 0)
    (hr : ∀ f ∈ s, ∀ x (i : Fin n), ∃ c : ℂ, c ≠ 0 ∧ ∀ b : Bool,
      (c * U.mulVec (fun y => ∏ i, (f i (y i) : ℂ)) (Function.update x i b)).im = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, (c * U i j).im = 0 := by
  apply projectively_real_of_real_product_images U hU
  have he := real_images_of_dense
    (fun f : Fin n → Bool → ℝ => U.mulVec (fun y => ∏ i, (f i (y i) : ℂ)))
    (by unfold Matrix.mulVec dotProduct; fun_prop) hs
    (fun f hf => projectively_real_of_unary_slices _ (hn f hf) (hr f hf))
  intro v hv
  obtain ⟨f,hf⟩ := hv
  have hv' : v = fun y => ∏ i, (f i (y i) : ℂ) := funext hf
  rw [hv']
  exact he f

/-- Finite exceptional parameters do not affect reality on an open complex
orbit. This is purely a closed-cone/density argument. -/
theorem real_on_open_of_finite_exceptions {ι : Type*}
    (f : ℂ → (ι → ℂ)) (hf : Continuous f) {s E : Set ℂ}
    (hs : IsOpen s) (hE : E.Finite)
    (hr : ∀ z ∈ s, z ∉ E → ProjectivelyRealVector (f z)) :
    ∀ z ∈ s, ProjectivelyRealVector (f z) := by
  intro z hz
  have hd : Dense Eᶜ := by
    have he : (Set.univ : Set ℂ) \ E = Eᶜ := by ext z; simp
    rw [← he]
    exact (dense_univ : Dense (Set.univ : Set ℂ)).sdiff_finite hE
  have hc : IsClosed {z | ProjectivelyRealVector (f z)} :=
    (isClosed_projectivelyRealVector ι).preimage hf
  apply closure_minimal (s := s ∩ Eᶜ) (fun z hz => hr z hz.1 hz.2) hc
  exact hs.inter_closure ⟨hz, hd z⟩

/-- The local pencil obstruction survives any finite set of generic compiler
exceptions. The available neighborhood may be arbitrarily small. -/
theorem pencil_proportional_of_finite_exceptions (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (E : Set ℂ) (hE : E.Finite)
    (hr : ∀ᶠ z : ℂ in 𝓝 0, z ∉ E →
      ProjectivelyRealMatrix ((A : UnaryMatrix) + z • B)) :
    ∃ c : ℂ, B = c • (A : UnaryMatrix) := by
  obtain ⟨s,hs,hso,hs0⟩ := mem_nhds_iff.mp hr
  have hreal := real_on_open_of_finite_exceptions
    (fun (z : ℂ) (p : Fin 2 × Fin 2) => ((A : UnaryMatrix) + z • B) p.1 p.2)
    (by fun_prop) hso hE (fun z hz he => by
      obtain ⟨c,hc,hr⟩ := hs hz he
      exact ⟨c,hc,fun p => hr p.1 p.2⟩)
  apply pencil_proportional_of_eventually_real A B
  filter_upwards [hso.mem_nhds hs0] with z hz
  obtain ⟨c,hc,hr⟩ := hreal z hz
  exact ⟨c,hc,fun i j => hr (i,j)⟩

/-- The actual closed-group alternative supplies projective reality for every
reversible pencil value, including disconnected components. The remaining
physical input is precisely local membership with finite compiler exceptions. -/
theorem pencil_proportional_of_real_group_local
    (H : Subgroup UnaryMatrixˣ) (hH : IsClosed (H : Set UnaryMatrixˣ))
    (hSL : (RealComplexControlIntegration.realSLtoComplexGL (ι := Fin 2)).range ≤ H)
    (hnot : ¬ (Matrix.SpecialLinearGroup.toGL :
      SpecialLinearGroup (Fin 2) ℂ →* UnaryMatrixˣ).range ≤ H)
    (A : UnaryMatrixˣ) (B : UnaryMatrix) (E : Set ℂ) (hE : E.Finite)
    (hmem : ∀ᶠ z : ℂ in 𝓝 0, z ∉ E → ∃ g : UnaryMatrixˣ,
      g ∈ H ∧ (g : UnaryMatrix) = (A : UnaryMatrix) + z • B) :
    ∃ c : ℂ, B = c • (A : UnaryMatrix) := by
  have hreal := (ClosedGroupComplexAlternative.complex_SL_or_projectively_real
    H hH hSL).resolve_left hnot
  apply pencil_proportional_of_finite_exceptions A B E hE
  filter_upwards [hmem] with z hz
  intro he
  obtain ⟨g,hg,hge⟩ := hz he
  rw [← hge]
  exact hreal g hg

end AmplitudeNorm.CoherentRealFrameRecovery
