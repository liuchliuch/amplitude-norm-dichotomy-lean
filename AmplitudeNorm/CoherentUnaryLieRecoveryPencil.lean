import AmplitudeNorm.CoherentUnaryLieRecoveryNormalizer
import Mathlib.Topology.Instances.Matrix

/-! A finite-sample algebraic obstruction to compact unary control. A complex
linear pencil cannot remain projectively unitary unless it is projectively
constant. No analytic or Lie-group classification is assumed. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume
open scoped Topology

/-- Scalar Gram is the algebraic condition satisfied by projective unitaries.
We allow zero and arbitrary complex scalars, making the obstruction stronger. -/
def ScalarGram (M : UnaryMatrix) : Prop := ∃ c : ℂ, M.conjTranspose * M = c • 1

/-- Four samples recover the polarized Gram product. -/
theorem crossGram_scalar_of_four_samples (A B : UnaryMatrix)
    (hplus : ScalarGram (A + B)) (hminus : ScalarGram (A - B))
    (hiplus : ScalarGram (A + Complex.I • B))
    (himinus : ScalarGram (A - Complex.I • B)) :
    ∃ z : ℂ, A.conjTranspose * B = z • 1 := by
  obtain ⟨a,ha⟩ := hplus
  obtain ⟨b,hb⟩ := hminus
  obtain ⟨c,hc⟩ := hiplus
  obtain ⟨d,hd⟩ := himinus
  refine ⟨(a - b - Complex.I * (c - d))/4, ?_⟩
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
    mul_add, add_mul, mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul] at ha hb hc hd
  linear_combination (norm := (match_scalars <;> ring_nf <;> simp [Complex.I_sq])) (1/4 : ℂ) • ha - (1/4 : ℂ) • hb -
    (Complex.I/4) • hc + (Complex.I/4) • hd

/-- An invertible scalar-Gram base and scalar cross-Gram force proportionality. -/
theorem proportional_of_scalar_crossGram (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hA : ScalarGram (A : UnaryMatrix))
    (hcross : ∃ z : ℂ, (A : UnaryMatrix).conjTranspose * B = z • 1) :
    ∃ z : ℂ, B = z • (A : UnaryMatrix) := by
  obtain ⟨c,hc⟩ := hA
  obtain ⟨z,hz⟩ := hcross
  have hcancel : (↑(A⁻¹) : UnaryMatrix).conjTranspose * (A : UnaryMatrix).conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul]
    simp
  have hc' := congrArg (fun M : UnaryMatrix => (↑(A⁻¹) : UnaryMatrix).conjTranspose * M) hc
  have hz' := congrArg (fun M : UnaryMatrix => (↑(A⁻¹) : UnaryMatrix).conjTranspose * M) hz
  simp only [← mul_assoc, hcancel, one_mul, Matrix.mul_smul, mul_one] at hc' hz'
  have hc0 : c ≠ 0 := by
    intro he
    have hzero : (A : UnaryMatrix) = 0 := by simpa [he] using hc'
    exact Units.ne_zero A hzero
  refine ⟨z / c, ?_⟩
  rw [hz', hc', smul_smul]
  congr 1
  field_simp

/-- A five-point test excludes every genuinely nonconstant complex pencil from
projective unitaries. The four nonzero samples need not be invertible. -/
theorem pencil_proportional_of_scalarGram_samples (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hzero : ScalarGram (A : UnaryMatrix))
    (hplus : ScalarGram ((A : UnaryMatrix) + B))
    (hminus : ScalarGram ((A : UnaryMatrix) - B))
    (hiplus : ScalarGram ((A : UnaryMatrix) + Complex.I • B))
    (himinus : ScalarGram ((A : UnaryMatrix) - Complex.I • B)) :
    ∃ z : ℂ, B = z • (A : UnaryMatrix) :=
  proportional_of_scalar_crossGram A B hzero
    (crossGram_scalar_of_four_samples _ _ hplus hminus hiplus himinus)

/-- A nonconstant pencil has a non-projectively-unitary sample among five fixed
complex parameters, with no density or genericity premise. -/
theorem nonconstant_pencil_not_all_scalarGram (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hnonconstant : ¬ ∃ z : ℂ, B = z • (A : UnaryMatrix)) :
    ¬ (∀ z : ℂ, ScalarGram ((A : UnaryMatrix) + z • B)) := by
  intro hall
  apply hnonconstant
  apply pencil_proportional_of_scalarGram_samples A B
  · simpa using hall 0
  · simpa using hall 1
  · simpa [sub_eq_add_neg] using hall (-1)
  · exact hall Complex.I
  · simpa [sub_eq_add_neg] using hall (-Complex.I)

/-- Every direction through an invertible base stays invertible near zero. -/
theorem eventually_isUnit_pencil (A : UnaryMatrixˣ) (B : UnaryMatrix) (c : ℂ) :
    ∀ᶠ r : ℂ in 𝓝 0, IsUnit ((A : UnaryMatrix) + (r * c) • B) := by
  have hd : (A : UnaryMatrix).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp A.isUnit)
  have hf : Continuous (fun r : ℂ => ((A : UnaryMatrix) + (r * c) • B).det) :=
    (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)).matrix_det
  have he : ∀ᶠ r : ℂ in 𝓝 0, ((A : UnaryMatrix) + (r * c) • B).det ≠ 0 :=
    hf.continuousAt.eventually_ne (by simpa using hd)
  filter_upwards [he] with r hr
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hr)

/-- It suffices to know compactness on the reversible members of the pencil.
Four nonzero sample parameters can be chosen simultaneously near the invertible
base, so singular exceptional parameters do not weaken the obstruction. -/
theorem pencil_proportional_of_invertible_scalarGram (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hcompact : ∀ z : ℂ, IsUnit ((A : UnaryMatrix) + z • B) →
      ScalarGram ((A : UnaryMatrix) + z • B)) :
    ∃ z : ℂ, B = z • (A : UnaryMatrix) := by
  have h1 := eventually_isUnit_pencil A B 1
  have h2 := eventually_isUnit_pencil A B (-1)
  have h3 := eventually_isUnit_pencil A B Complex.I
  have h4 := eventually_isUnit_pencil A B (-Complex.I)
  have he : ∀ᶠ r : ℂ in 𝓝[≠] 0, r ≠ 0 ∧
      IsUnit ((A : UnaryMatrix) + r • B) ∧
      IsUnit ((A : UnaryMatrix) - r • B) ∧
      IsUnit ((A : UnaryMatrix) + Complex.I • (r • B)) ∧
      IsUnit ((A : UnaryMatrix) - Complex.I • (r • B)) := by
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
      h3.filter_mono nhdsWithin_le_nhds, h4.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hr1 hr2 hr3 hr4 hr0
    refine ⟨hr0, ?_, ?_, ?_, ?_⟩
    · simpa using hr1
    · simpa [sub_eq_add_neg] using hr2
    · simpa [smul_smul, mul_comm] using hr3
    · simpa [smul_smul, mul_comm, sub_eq_add_neg] using hr4
  obtain ⟨r,hr0,hr1,hr2,hr3,hr4⟩ := he.exists
  have hz : ScalarGram (A : UnaryMatrix) := by simpa using hcompact 0 (by simpa using A.isUnit)
  have hp : ScalarGram ((A : UnaryMatrix) + r • B) := hcompact r hr1
  have hm : ScalarGram ((A : UnaryMatrix) - r • B) := by
    simpa [sub_eq_add_neg] using hcompact (-r) (by simpa [sub_eq_add_neg] using hr2)
  have hip : ScalarGram ((A : UnaryMatrix) + Complex.I • (r • B)) := by
    simpa [smul_smul] using hcompact (Complex.I * r) (by simpa [smul_smul] using hr3)
  have him : ScalarGram ((A : UnaryMatrix) - Complex.I • (r • B)) := by
    simpa [smul_smul, sub_eq_add_neg] using hcompact (-(Complex.I * r))
      (by simpa [smul_smul, sub_eq_add_neg] using hr4)
  obtain ⟨z,hz⟩ := pencil_proportional_of_scalarGram_samples A (r • B) hz hp hm hip him
  refine ⟨r⁻¹ * z, ?_⟩
  simpa [smul_smul, inv_mul_cancel₀ hr0] using congrArg (fun M : UnaryMatrix => r⁻¹ • M) hz

/-- A genuinely nonconstant complex pencil contains a reversible matrix outside
the projective unitary group. This is the compact-branch exclusion ingredient. -/
theorem exists_invertible_noncompact_pencil (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hnonconstant : ¬ ∃ z : ℂ, B = z • (A : UnaryMatrix)) :
    ∃ z : ℂ, IsUnit ((A : UnaryMatrix) + z • B) ∧
      ¬ ScalarGram ((A : UnaryMatrix) + z • B) := by
  by_contra! hall
  exact hnonconstant (pencil_proportional_of_invertible_scalarGram A B hall)

/-- Every scalar multiple of a unitary has scalar Gram. -/
theorem scalarGram_of_projectively_unitary {M : UnaryMatrix}
    (h : ∃ c : ℂ, ∃ U : UnaryMatrix, U.conjTranspose * U = 1 ∧ M = c • U) :
    ScalarGram M := by
  obtain ⟨c,U,hU,rfl⟩ := h
  refine ⟨star c * c, ?_⟩
  simp [Matrix.conjTranspose_smul, smul_smul, hU, mul_comm]

/-- The witness is outside even the scalar-saturated unitary group, hence also
outside scalar-saturated SU(2). The original physical pencil still must be supplied. -/
theorem exists_invertible_not_projectively_unitary (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hnonconstant : ¬ ∃ z : ℂ, B = z • (A : UnaryMatrix)) :
    ∃ z : ℂ, IsUnit ((A : UnaryMatrix) + z • B) ∧
      ¬ ∃ c : ℂ, ∃ U : UnaryMatrix, U.conjTranspose * U = 1 ∧
        (A : UnaryMatrix) + z • B = c • U := by
  obtain ⟨z,hz,hbad⟩ := exists_invertible_noncompact_pencil A B hnonconstant
  exact ⟨z,hz,fun h => hbad (scalarGram_of_projectively_unitary h)⟩

end AmplitudeNorm.CoherentUnaryLieRecovery
