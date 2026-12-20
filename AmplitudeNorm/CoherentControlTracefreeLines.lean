import AmplitudeNorm.CoherentControlSingularLines
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Complete finite-line restriction for genuinely available tracefree unary
maps in the finite-orthogonal-ray branch. -/
noncomputable section
namespace AmplitudeNorm.CoherentControl
open CompactUnary

/-- A tracefree scalar-unitary unary is a nonzero scalar times a Hermitian
involution. The square root is mathematical normalization only. -/
theorem tracefree_scalarUnitary_hermitian_line (M : QMatrix 1)
    (hM : IsScalarUnitary M) (ht : M.trace = 0) :
    ∃ r : ℂ, r ≠ 0 ∧ ∃ H : QMatrix 1, H.IsHermitian ∧ H*H = 1 ∧ M = r • H := by
  obtain ⟨c, hc, hg⟩ := hM
  have hcn : (c : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  have hdet : M.det ≠ 0 := by
    intro hd
    have he := congrArg Matrix.det hg
    rw [Matrix.det_mul, hd, mul_zero] at he
    exact scalar_det_ne_zero _ hcn he.symm
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-M.det) (by decide : 0 < 2)
  have hrn : r ≠ 0 := by intro hz; rw [hz, zero_pow (by decide)] at hr; exact hdet (neg_eq_zero.mp hr.symm)
  have hdg : star M.det * M.det = (c : ℂ)^2 := by
    have he := congrArg Matrix.det hg
    simpa only [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul, Matrix.det_one,
      mul_one, show Fintype.card (Bits 1) = 2 by decide] using he
  have hdn : Complex.normSq M.det = c^2 := by
    have he : ((Complex.normSq M.det : ℝ) : ℂ) = ((c^2 : ℝ) : ℂ) := by
      simpa only [Complex.normSq_eq_conj_mul_self, Complex.star_def, Complex.ofReal_pow] using hdg
    exact_mod_cast he
  have hrns : Complex.normSq r = c := by
    have he : (Complex.normSq r)^2 = c^2 := by
      rw [← map_pow, hr, Complex.normSq_neg, hdn]
    nlinarith [Complex.normSq_nonneg r]
  have hrs : star r * r = (c : ℂ) := by
    simpa only [Complex.normSq_eq_conj_mul_self, Complex.star_def] using congrArg Complex.ofReal hrns
  let H := r⁻¹ • M
  have hsq : H*H = 1 := by
    dsimp only [H]
    rw [Matrix.smul_mul, Matrix.mul_smul, tracefree_square M ht, smul_smul, smul_smul]
    have he : r⁻¹ * r⁻¹ * -M.det = 1 := by rw [← hr]; field_simp
    rw [he, one_smul]
  have hgram : H.conjTranspose * H = 1 := by
    dsimp only [H]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hg, smul_smul, smul_smul]
    have he : (star r)⁻¹ * r⁻¹ * (c : ℂ) = 1 := by
      rw [← hrs]
      field_simp [hrn, star_ne_zero.mpr hrn]
    change (star (r⁻¹) * r⁻¹ * (c : ℂ)) • (1 : QMatrix 1) = 1
    rw [star_inv₀, he, one_smul]
  have hherm : H.IsHermitian := by
    change H.conjTranspose = H
    calc
      H.conjTranspose = H.conjTranspose * (H*H) := by rw [hsq, Matrix.mul_one]
      _ = H := by rw [← Matrix.mul_assoc, hgram, Matrix.one_mul]
  refine ⟨r, hrn, H, hherm, hsq, ?_⟩
  simp only [H, smul_smul, mul_inv_cancel₀ hrn, one_smul]

/-- A finite union of nonzero lines covers all available nonzero tracefree
unaries. Every invertible representative is scalar-unitary; every remaining
representative is square-zero. -/
theorem finite_tracefree_projective_cover {G : Library}
    (hf : (orthogonalRaySet G).Finite)
    (v : Fin 3 → UnaryState) (hv : ∀ i, OrthogonalClosureState G (v i))
    (hd : Pairwise (fun i j => ProjectiveGrid.DistinctRays (coordinates (v i)) (coordinates (v j)))) :
    ∃ L : Set (QMatrix 1), L.Finite ∧
      (∀ A ∈ L, A ≠ 0 ∧ A.trace = 0 ∧ (IsScalarUnitary A ∨ A*A = 0)) ∧
      (∀ M : QMatrix 1, M ∈ PhysicalFlowClosure.physicalClosure G 1 →
        M.trace = 0 → M ≠ 0 → ∃ A ∈ L, ∃ c : ℂ, c ≠ 0 ∧ M = c • A) := by
  obtain ⟨R, hRf, hR, hRcover⟩ := finite_reversible_projective_cover hf v hv hd
  obtain ⟨N, hNf, hN, hNcover⟩ := finite_singular_tracefree_cover hf
  let L := {A ∈ R | A.trace = 0} ∪ N
  refine ⟨L, (hRf.subset (by intro A h; exact h.1)).union hNf, ?_, ?_⟩
  · intro A hA
    rcases hA with hA | hA
    · have h := hR A hA.1
      exact ⟨h.1.ne_zero, hA.2, Or.inl h.2.2.2⟩
    · have h := hN A hA
      exact ⟨h.1, h.2.1, Or.inr h.2.2⟩
  · intro M hm ht hn
    by_cases hdet : M.det = 0
    · obtain ⟨A, hA, c, hc, he⟩ := hNcover M hm ht hdet hn
      exact ⟨A, Or.inr hA, c, hc, he⟩
    · have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
      obtain ⟨A, hA, c, hc, he⟩ := hRcover M hunit hm (tracefree_inverse_available M hm ht hdet)
      have hat : A.trace = 0 := by
        rw [he, Matrix.trace_smul] at ht
        exact (mul_eq_zero.mp ht).resolve_left hc
      exact ⟨A, Or.inl ⟨hA, hat⟩, c, hc, he⟩

end AmplitudeNorm.CoherentControl
