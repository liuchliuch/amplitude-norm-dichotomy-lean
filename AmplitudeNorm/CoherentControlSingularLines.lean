import AmplitudeNorm.CoherentControlThreeRays

/-! Singular tracefree unary maps lie in finitely many literal nilpotent
matrix lines when the orthogonally available ray set is finite. -/
noncomputable section
namespace AmplitudeNorm.CoherentControl
open CompactUnary

/-- The unique nilpotent line with image and kernel equal to a given ray. -/
def nilpotentRayMatrix (v : ℂ × ℂ) : QMatrix 1 := fun y x =>
  (if y 0 then v.2 else v.1) * (if x 0 then v.1 else -v.2)

def canonicalRay : Option ℂ → ℂ × ℂ
  | none => (0, 1)
  | some z => (1, z)

theorem canonicalRay_nonzero (q : Option ℂ) : ProjectiveGrid.NonzeroRay (canonicalRay q) := by
  cases q <;> simp [canonicalRay, ProjectiveGrid.NonzeroRay]

theorem nilpotentRayMatrix_nonzero (v : ℂ × ℂ) (hv : ProjectiveGrid.NonzeroRay v) :
    nilpotentRayMatrix v ≠ 0 := by
  intro hz
  rcases hv with h | h
  · have he := congrArg (fun M : QMatrix 1 => M (fun _ => false) (fun _ => true)) hz
    exact (mul_ne_zero h h) (by simpa [nilpotentRayMatrix] using he)
  · have he := congrArg (fun M : QMatrix 1 => M (fun _ => true) (fun _ => false)) hz
    exact (mul_ne_zero h (neg_ne_zero.mpr h)) (by simpa [nilpotentRayMatrix] using he)

@[simp] theorem nilpotentRayMatrix_trace (v : ℂ × ℂ) : (nilpotentRayMatrix v).trace = 0 := by
  simp [Matrix.trace, Matrix.diag_apply, unary_sum, nilpotentRayMatrix]
  ring

@[simp] theorem nilpotentRayMatrix_det (v : ℂ × ℂ) : (nilpotentRayMatrix v).det = 0 := by
  rw [unary_det]
  simp only [nilpotentRayMatrix, Bool.false_eq_true, ↓reduceIte]
  ring

@[simp] theorem nilpotentRayMatrix_square (v : ℂ × ℂ) :
    nilpotentRayMatrix v * nilpotentRayMatrix v = 0 := by
  rw [tracefree_square _ (nilpotentRayMatrix_trace v), nilpotentRayMatrix_det]
  simp

/-- Homogeneous normalization supplies a fixed representative for every ray. -/
theorem nilpotentRayMatrix_normalize (v : ℂ × ℂ) :
    nilpotentRayMatrix v = (ProjectiveGrid.rayScale v)^2 •
      nilpotentRayMatrix (canonicalRay (ProjectiveGrid.chart v)) := by
  classical
  ext y x
  by_cases h : v.1 = 0
  · cases hy : y 0 <;> cases hx : x 0 <;>
      simp [nilpotentRayMatrix, canonicalRay, ProjectiveGrid.chart, ProjectiveGrid.rayScale, h, hy, hx] <;> ring
  · cases hy : y 0 <;> cases hx : x 0 <;>
      simp only [nilpotentRayMatrix, canonicalRay, ProjectiveGrid.chart, ProjectiveGrid.rayScale,
        h, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, hy, hx, Bool.false_eq_true] <;> field_simp [h] <;> ring

/-- For a singular tracefree map, a nonzero offdiagonal entry identifies its
nilpotent line directly from the corresponding physical column. -/
theorem singular_tracefree_column_identities (M : QMatrix 1) (ht : M.trace = 0) (hd : M.det = 0) :
    nilpotentRayMatrix (coordinates (unaryColumn M true)) =
      M (fun _ => false) (fun _ => true) • M ∧
    nilpotentRayMatrix (coordinates (unaryColumn M false)) =
      (-M (fun _ => true) (fun _ => false)) • M := by
  have hdiag : M (fun _ => true) (fun _ => true) = -M (fun _ => false) (fun _ => false) := by
    have he : M (fun _ => false) (fun _ => false) + M (fun _ => true) (fun _ => true) = 0 := by
      simpa only [Matrix.trace, Matrix.diag_apply, unary_sum] using ht
    linear_combination he
  rw [unary_det, hdiag] at hd
  constructor <;> ext y x <;>
    have hy : y = fun _ => y 0 := funext (fun i => congrArg y (Subsingleton.elim i 0))
  all_goals
    have hx : x = fun _ => x 0 := funext (fun i => congrArg x (Subsingleton.elim i 0))
    rw [hy, hx]
    cases y 0 <;> cases x 0 <;>
      simp only [nilpotentRayMatrix, coordinates, unaryColumn, Matrix.smul_apply,
        smul_eq_mul, Bool.false_eq_true, ↓reduceIte, hdiag] <;>
      first | (ring; done) | (linear_combination hd; done) | (linear_combination -hd; done)

/-- Every nonzero column of a tracefree available map is orthogonally
available. This includes singular columns and does not assume coherence. -/
theorem tracefree_column_orthogonalState {G : Library} (M : QMatrix 1)
    (hm : M ∈ PhysicalFlowClosure.physicalClosure G 1) (ht : M.trace = 0)
    (b : Bool) (hn : unaryColumn M b ≠ 0) : OrthogonalClosureState G (unaryColumn M b) := by
  let w := unaryColumn M.conjTranspose (!b)
  have hdiag : M (fun _ => true) (fun _ => true) = -M (fun _ => false) (fun _ => false) := by
    have he : M (fun _ => false) (fun _ => false) + M (fun _ => true) (fun _ => true) = 0 := by
      simpa only [Matrix.trace, Matrix.diag_apply, unary_sum] using ht
    linear_combination he
  have hwn : w ≠ 0 := by
    intro hz
    have h₀ := congrArg (fun v : UnaryState => v (fun _ => false) Fin.elim0) hz
    have h₁ := congrArg (fun v : UnaryState => v (fun _ => true) Fin.elim0) hz
    have hv := nonzero_coordinates _ hn
    cases b <;>
      simp only [w, unaryColumn, Bool.not_false, Bool.not_true, Matrix.conjTranspose_apply,
        Matrix.zero_apply, star_eq_zero, hdiag, neg_eq_zero] at h₀ h₁ <;>
      simp_all [coordinates, unaryColumn, ProjectiveGrid.NonzeroRay, hdiag]
  refine ⟨unaryColumn_available M hm b, hn, w,
    unaryColumn_available _ (rectangular_adjoint hm) (!b), hwn, ?_⟩
  ext y x
  have hy : y = Fin.elim0 := Subsingleton.elim _ _
  have hx : x = Fin.elim0 := Subsingleton.elim _ _
  rw [hy, hx]
  exact tracefree_column_orthogonal M ht b

/-- A nonzero singular tracefree available matrix belongs to the canonical
nilpotent line of one genuinely orthogonally available column ray. -/
theorem singular_tracefree_canonical_line {G : Library} (M : QMatrix 1)
    (hm : M ∈ PhysicalFlowClosure.physicalClosure G 1) (ht : M.trace = 0)
    (hd : M.det = 0) (hn : M ≠ 0) :
    ∃ q ∈ orthogonalRaySet G, ∃ c : ℂ, c ≠ 0 ∧ M = c • nilpotentRayMatrix (canonicalRay q) := by
  obtain ⟨htrue, hfalse⟩ := singular_tracefree_column_identities M ht hd
  have chooseColumn (b : Bool) (c : ℂ) (hc : c ≠ 0)
      (he : nilpotentRayMatrix (coordinates (unaryColumn M b)) = c • M) :
      ∃ q ∈ orthogonalRaySet G, ∃ d : ℂ, d ≠ 0 ∧ M = d • nilpotentRayMatrix (canonicalRay q) := by
    have hv : unaryColumn M b ≠ 0 := by
      intro hz
      have hz' : nilpotentRayMatrix (coordinates (unaryColumn M b)) = 0 := by
        rw [hz]
        ext y x
        simp [coordinates, nilpotentRayMatrix]
      rw [hz'] at he
      exact hn ((smul_eq_zero.mp he.symm).resolve_left hc)
    let q := ProjectiveGrid.chart (coordinates (unaryColumn M b))
    let r := ProjectiveGrid.rayScale (coordinates (unaryColumn M b))
    have hr : r ≠ 0 := ProjectiveGrid.rayScale_ne_zero _ (nonzero_coordinates _ hv)
    refine ⟨q, ⟨unaryColumn M b, tracefree_column_orthogonalState M hm ht b hv, rfl⟩,
      c⁻¹ * r^2, mul_ne_zero (inv_ne_zero hc) (pow_ne_zero _ hr), ?_⟩
    have he' := congrArg (fun A : QMatrix 1 => c⁻¹ • A) he
    rw [nilpotentRayMatrix_normalize] at he'
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using he'.symm
  by_cases hb : M (fun _ => false) (fun _ => true) = 0
  · have hc : M (fun _ => true) (fun _ => false) ≠ 0 := by
      intro hc
      apply hn
      have hdiag : M (fun _ => true) (fun _ => true) = -M (fun _ => false) (fun _ => false) := by
        have he : M (fun _ => false) (fun _ => false) + M (fun _ => true) (fun _ => true) = 0 := by
          simpa only [Matrix.trace, Matrix.diag_apply, unary_sum] using ht
        linear_combination he
      rw [unary_det, hdiag, hb, hc] at hd
      have ha : M (fun _ => false) (fun _ => false) = 0 := by
        have he : M (fun _ => false) (fun _ => false) * M (fun _ => false) (fun _ => false) = 0 := by
          linear_combination -hd
        exact (mul_eq_zero.mp he).elim id id
      ext y x
      have hy : y = fun _ => y 0 := funext (fun i => congrArg y (Subsingleton.elim i 0))
      have hx : x = fun _ => x 0 := funext (fun i => congrArg x (Subsingleton.elim i 0))
      rw [hy, hx]
      cases y 0 <;> cases x 0 <;> simp [hb, hc, ha, hdiag]
    exact chooseColumn false _ (neg_ne_zero.mpr hc) hfalse
  · exact chooseColumn true _ hb htrue

/-- Singular tracefree maps therefore occupy finitely many nonzero nilpotent
lines whenever Q is finite. -/
theorem finite_singular_tracefree_cover {G : Library} (hf : (orthogonalRaySet G).Finite) :
    ∃ L : Set (QMatrix 1), L.Finite ∧
      (∀ A ∈ L, A ≠ 0 ∧ A.trace = 0 ∧ A*A = 0) ∧
      (∀ M : QMatrix 1, M ∈ PhysicalFlowClosure.physicalClosure G 1 →
        M.trace = 0 → M.det = 0 → M ≠ 0 →
        ∃ A ∈ L, ∃ c : ℂ, c ≠ 0 ∧ M = c • A) := by
  refine ⟨(fun q => nilpotentRayMatrix (canonicalRay q)) '' orthogonalRaySet G, hf.image _, ?_, ?_⟩
  · rintro A ⟨q, hq, rfl⟩
    exact ⟨nilpotentRayMatrix_nonzero _ (canonicalRay_nonzero q),
      nilpotentRayMatrix_trace _, nilpotentRayMatrix_square _⟩
  · intro M hm ht hd hn
    obtain ⟨q, hq, c, hc, he⟩ := singular_tracefree_canonical_line M hm ht hd hn
    exact ⟨_, ⟨q, hq, rfl⟩, c, hc, he⟩

end AmplitudeNorm.CoherentControl
