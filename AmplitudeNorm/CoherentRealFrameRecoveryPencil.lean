import AmplitudeNorm.CoherentRealFrameRecoveryRigidity
import AmplitudeNorm.CoherentUnaryLieRecoveryPencil

/-! Four-point polarization excludes genuinely complex pencils from the real
projective locus. This is algebraic, not a holomorphic open mapping assumption. -/
noncomputable section
namespace AmplitudeNorm.CoherentRealFrameRecovery
open Matrix CoherentUnaryLieResume
open scoped Topology

def ProjectivelyRealVector {ι : Type*} (v : ι → ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ i, (c * v i).im = 0

/-- Reality up to phase implies every conjugate coordinate wedge vanishes. -/
theorem conjugate_wedge_zero {ι : Type*} {v : ι → ℂ}
    (h : ProjectivelyRealVector v) (i j : ι) :
    v i * star (v j) - v j * star (v i) = 0 := by
  obtain ⟨d,hd⟩ := conjugate_eq_smul_of_projectively_real v h
  have hi := congrFun hd i
  have hj := congrFun hd j
  change star (v i) = d * v i at hi
  change star (v j) = d * v j at hj
  rw [hi,hj]
  ring

/-- Four real projective samples force the polarized cross wedges to vanish. -/
theorem cross_wedge_of_four_samples {ι : Type*} (A B : ι → ℂ)
    (hp : ProjectivelyRealVector (A + B))
    (hm : ProjectivelyRealVector (A - B))
    (hip : ProjectivelyRealVector (A + Complex.I • B))
    (him : ProjectivelyRealVector (A - Complex.I • B)) (i j : ι) :
    A i * star (B j) - A j * star (B i) = 0 := by
  have h1 := conjugate_wedge_zero hp i j
  have h2 := conjugate_wedge_zero hm i j
  have h3 := conjugate_wedge_zero hip i j
  have h4 := conjugate_wedge_zero him i j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    star_add, star_sub, star_mul, Complex.star_def, Complex.conj_I] at h1 h2 h3 h4 ⊢
  linear_combination (norm := (ring_nf; simp [Complex.I_sq]))
    (1/4 : ℂ) * h1 - (1/4 : ℂ) * h2 + (Complex.I/4) * h3 - (Complex.I/4) * h4

/-- Five samples suffice in every finite or infinite coordinate space. -/
theorem proportional_of_real_samples {ι : Type*} (A B : ι → ℂ)
    (hA : A ≠ 0) (h0 : ProjectivelyRealVector A)
    (hp : ProjectivelyRealVector (A + B))
    (hm : ProjectivelyRealVector (A - B))
    (hip : ProjectivelyRealVector (A + Complex.I • B))
    (him : ProjectivelyRealVector (A - Complex.I • B)) :
    ∃ z : ℂ, B = z • A := by
  classical
  obtain ⟨k,hk⟩ : ∃ k, A k ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hA (funext hh)
  obtain ⟨d,hd⟩ := conjugate_eq_smul_of_projectively_real A h0
  refine ⟨star (star (B k) / A k) * d, ?_⟩
  funext i
  have hw := cross_wedge_of_four_samples A B hp hm hip him i k
  have he : star (B i) = (star (B k) / A k) * A i := by
    apply (mul_left_cancel₀ hk)
    have hh := sub_eq_zero.mp hw
    calc
      A k * star (B i) = A i * star (B k) := hh.symm
      _ = A k * (star (B k) / A k * A i) := by field_simp
  have hh := congrArg star he
  have ha := congrFun hd i
  change star (A i) = d * A i at ha
  simpa [star_mul, ha, mul_comm, mul_left_comm, mul_assoc] using hh

/-- Matrix version used by the actual unary closed-group branch. -/
def ProjectivelyRealMatrix (M : UnaryMatrix) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, (c * M i j).im = 0

theorem pencil_proportional_of_real_samples (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (h0 : ProjectivelyRealMatrix (A : UnaryMatrix))
    (hp : ProjectivelyRealMatrix ((A : UnaryMatrix) + B))
    (hm : ProjectivelyRealMatrix ((A : UnaryMatrix) - B))
    (hip : ProjectivelyRealMatrix ((A : UnaryMatrix) + Complex.I • B))
    (him : ProjectivelyRealMatrix ((A : UnaryMatrix) - Complex.I • B)) :
    ∃ z : ℂ, B = z • (A : UnaryMatrix) := by
  let a : Fin 2 × Fin 2 → ℂ := fun p => (A : UnaryMatrix) p.1 p.2
  let b : Fin 2 × Fin 2 → ℂ := fun p => B p.1 p.2
  have lift (M : UnaryMatrix) (h : ProjectivelyRealMatrix M) :
      ProjectivelyRealVector (fun p : Fin 2 × Fin 2 => M p.1 p.2) := by
    obtain ⟨c,hc,hr⟩ := h
    exact ⟨c,hc,fun p => hr p.1 p.2⟩
  have ha : a ≠ 0 := by
    intro hz
    apply Units.ne_zero A
    ext i j
    exact congrFun hz (i,j)
  obtain ⟨z,hz⟩ := proportional_of_real_samples a b ha (lift _ h0)
    (lift _ hp) (lift _ hm) (lift _ hip) (lift _ him)
  refine ⟨z, ?_⟩
  ext i j
  exact congrFun hz (i,j)

/-- A neighborhood of the invertible base suffices; the pencil is not required
available globally. This is the form needed for an off-circle open orbit. -/
theorem pencil_proportional_of_eventually_real (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hreal : ∀ᶠ z : ℂ in 𝓝 0, ProjectivelyRealMatrix ((A : UnaryMatrix) + z • B)) :
    ∃ z : ℂ, B = z • (A : UnaryMatrix) := by
  have hs (c : ℂ) : ∀ᶠ r : ℂ in 𝓝 0,
      ProjectivelyRealMatrix ((A : UnaryMatrix) + (r * c) • B) := by
    have ht : Filter.Tendsto (fun r : ℂ => r * c) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun r : ℂ => r * c) 0 := by fun_prop
      convert hc.tendsto using 1; simp
    exact ht.eventually hreal
  have he : ∀ᶠ r : ℂ in 𝓝[≠] 0, r ≠ 0 ∧
      ProjectivelyRealMatrix ((A : UnaryMatrix) + r • B) ∧
      ProjectivelyRealMatrix ((A : UnaryMatrix) - r • B) ∧
      ProjectivelyRealMatrix ((A : UnaryMatrix) + Complex.I • (r • B)) ∧
      ProjectivelyRealMatrix ((A : UnaryMatrix) - Complex.I • (r • B)) := by
    filter_upwards [(hs 1).filter_mono nhdsWithin_le_nhds,
      (hs (-1)).filter_mono nhdsWithin_le_nhds,
      (hs Complex.I).filter_mono nhdsWithin_le_nhds,
      (hs (-Complex.I)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r h1 h2 h3 h4 h0
    refine ⟨h0, ?_, ?_, ?_, ?_⟩
    · simpa using h1
    · simpa [sub_eq_add_neg] using h2
    · simpa [smul_smul, mul_comm] using h3
    · simpa [smul_smul, mul_comm, sub_eq_add_neg] using h4
  obtain ⟨r,hr,h1,h2,h3,h4⟩ := he.exists
  have h0 : ProjectivelyRealMatrix (A : UnaryMatrix) := by
    simpa using (mem_of_mem_nhds hreal)
  obtain ⟨z,hz⟩ := pencil_proportional_of_real_samples A (r • B) h0 h1 h2 h3 h4
  refine ⟨r⁻¹ * z, ?_⟩
  simpa [smul_smul, inv_mul_cancel₀ hr] using congrArg (fun M : UnaryMatrix => r⁻¹ • M) hz

/-- Singular exceptions are harmless near the invertible base. -/
theorem pencil_proportional_of_locally_invertible_real (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hreal : ∀ᶠ z : ℂ in 𝓝 0, IsUnit ((A : UnaryMatrix) + z • B) →
      ProjectivelyRealMatrix ((A : UnaryMatrix) + z • B)) :
    ∃ z : ℂ, B = z • (A : UnaryMatrix) := by
  apply pencil_proportional_of_eventually_real A B
  filter_upwards [hreal, CoherentUnaryLieRecovery.eventually_isUnit_pencil A B 1] with z hz hu
  exact hz (by simpa using hu)

end AmplitudeNorm.CoherentRealFrameRecovery
