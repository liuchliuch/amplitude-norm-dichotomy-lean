import AmplitudeNorm.CoherentControlFrameCovariance

/-! Finiteness of orthogonally available rays forces every reversible unary
map to be scalar-unitary. This proves the positive-spectrum part of the finite
orthogonal-ray bootstrap using actual forward closure. -/
noncomputable section
namespace AmplitudeNorm.CoherentControl
open CompactUnary
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- A nonzero preparable state with a nonzero preparable orthogonal companion. -/
def OrthogonalClosureState (G : Library) (v : UnaryState) : Prop :=
  v ∈ rectangularClosure G 0 1 ∧ v ≠ 0 ∧
    ∃ w : UnaryState, w ∈ rectangularClosure G 0 1 ∧ w ≠ 0 ∧ v.conjTranspose * w = 0

def orthogonalRaySet (G : Library) : Set (Option ℂ) :=
  (fun v : UnaryState => ProjectiveGrid.chart (coordinates v)) '' {v | OrthogonalClosureState G v}

/-- A reversible unary transports orthogonal pairs by the inverse adjoint.
No assumption that the unary preserves inner products is used. -/
theorem orthogonalState_mul {G : Library} (M : QMatrix 1) (hM : IsUnit M)
    (hm : M ∈ PhysicalFlowClosure.physicalClosure G 1)
    (hi : M⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1)
    (v : UnaryState) (hv : OrthogonalClosureState G v) : OrthogonalClosureState G (M * v) := by
  obtain ⟨hva, hvn, w, hwa, hwn, horth⟩ := hv
  have hleft : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hright : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hvn' : M * v ≠ 0 := by
    intro hz
    have he := congrArg (fun A : UnaryState => M⁻¹ * A) hz
    exact hvn (by simpa only [← Matrix.mul_assoc, hleft, Matrix.one_mul, Matrix.mul_zero] using he)
  have hwn' : M⁻¹.conjTranspose * w ≠ 0 := by
    intro hz
    have he := congrArg (fun A : UnaryState => M.conjTranspose * A) hz
    have hstar : M.conjTranspose * M⁻¹.conjTranspose = 1 := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose hleft
    exact hwn (by simpa only [← Matrix.mul_assoc, hstar, Matrix.one_mul, Matrix.mul_zero] using he)
  refine ⟨rectangular_mul hm hva, hvn', M⁻¹.conjTranspose * w,
    rectangular_mul (rectangular_adjoint hi) hwa, hwn', ?_⟩
  have hstar : M.conjTranspose * M⁻¹.conjTranspose = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose hleft
  rw [Matrix.conjTranspose_mul]
  calc
    _ = v.conjTranspose * (M.conjTranspose * M⁻¹.conjTranspose) * w := by
      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hstar, Matrix.mul_one, horth]

/-- All nonnegative iterates remain in the same genuine orthogonal-ray set. -/
theorem orthogonalState_pow_mul {G : Library} (M : QMatrix 1) (hM : IsUnit M)
    (hm : M ∈ PhysicalFlowClosure.physicalClosure G 1)
    (hi : M⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1)
    (v : UnaryState) (hv : OrthogonalClosureState G v) (n : ℕ) :
    OrthogonalClosureState G (M^n * v) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    simpa only [pow_succ', Matrix.mul_assoc] using orthogonalState_mul M hM hm hi _ ih

/-- Spectral coordinates of a strictly positive unary. The frame is only a
mathematical certificate, never a gate admitted into the library. -/
theorem positive_unary_spectral_data (P : QMatrix 1) (hp : P.PosDef) :
    ∃ W : QMatrix 1, ∃ a b : ℝ,
      W.conjTranspose * W = 1 ∧ W * W.conjTranspose = 1 ∧
      0 < a ∧ 0 < b ∧
      W * P = Matrix.diagonal (fun x : Bits 1 => ((if x 0 then b else a : ℝ) : ℂ)) * W := by
  let U := hp.isHermitian.eigenvectorUnitary
  let a := hp.isHermitian.eigenvalues (fun _ => false)
  let b := hp.isHermitian.eigenvalues (fun _ => true)
  have heu : (U : QMatrix 1).conjTranspose * U = 1 := Unitary.coe_star_mul_self U
  have hue : (U : QMatrix 1) * (U : QMatrix 1).conjTranspose = 1 := Unitary.coe_mul_star_self U
  have hd : (U : QMatrix 1).conjTranspose * P * U =
      Matrix.diagonal (fun x : Bits 1 => ((if x 0 then b else a : ℝ) : ℂ)) := by
    have hs := hp.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_star_apply] at hs
    convert hs using 1
    congr 1
    funext x
    have hx : x = fun _ => x 0 := funext (fun i => congrArg x (Subsingleton.elim i 0))
    change ((if x 0 then b else a : ℝ) : ℂ) = (hp.isHermitian.eigenvalues x : ℂ)
    cases h : x 0
    · have he : x = fun _ => false := hx.trans (congrArg (fun b : Bool => fun _ : Fin 1 => b) h)
      rw [he]; rfl
    · have he : x = fun _ => true := hx.trans (congrArg (fun b : Bool => fun _ : Fin 1 => b) h)
      rw [he]; rfl
  refine ⟨(U : QMatrix 1).conjTranspose, a, b, ?_, ?_, hp.eigenvalues_pos _, hp.eigenvalues_pos _, ?_⟩
  · simpa using hue
  · simpa using heu
  · have he := congrArg (fun M : QMatrix 1 => M * (U : QMatrix 1).conjTranspose) hd
    simpa only [Matrix.mul_assoc, hue, Matrix.mul_one] using he

/-- Coordinate evaluation of an arbitrary positive matrix orbit. -/
theorem framed_power (P W : QMatrix 1) (d : Bits 1 → ℂ)
    (hW : W * P = Matrix.diagonal d * W) (v : UnaryState) (n : ℕ) (x : Bits 1) (z : Bits 0) :
    (W * (P^n * v)) x z = d x ^ n * (W * v) x z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : W * (P^(n+1) * v) = Matrix.diagonal d * (W * (P^n * v)) := by
      rw [pow_succ']
      simp only [← Matrix.mul_assoc, hW]
    rw [he, Matrix.diagonal_mul, ih, pow_succ']
    ring

/-- Distinct transformed rays must have distinct original rays; no physical
availability of the coordinate transformation is assumed. -/
theorem distinct_coordinates_of_mul (W : QMatrix 1) (v w : UnaryState)
    (h : ProjectiveGrid.DistinctRays (coordinates (W*v)) (coordinates (W*w))) :
    ProjectiveGrid.DistinctRays (coordinates v) (coordinates w) := by
  intro he
  apply h
  apply sub_eq_zero.mp
  rw [coordinates_wedge_mul, sub_eq_zero.mpr he, mul_zero]

/-- A nonscalar reversible positive unary would generate an infinite family
of orthogonally available rays from any non-eigenray. -/
theorem infinite_orthogonal_rays_of_positive_orbit {G : Library}
    (P W : QMatrix 1) (hP : IsUnit P)
    (hm : P ∈ PhysicalFlowClosure.physicalClosure G 1)
    (hi : P⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hW : W * P = Matrix.diagonal (fun x : Bits 1 => ((if x 0 then b else a : ℝ) : ℂ)) * W)
    (v : UnaryState) (hv : OrthogonalClosureState G v)
    (h₀ : (coordinates (W*v)).1 ≠ 0) (h₁ : (coordinates (W*v)).2 ≠ 0) :
    (orthogonalRaySet G).Infinite := by
  let f : ℕ → Option ℂ := fun n => ProjectiveGrid.chart (coordinates (P^n * v))
  have hcoords (n : ℕ) : coordinates (W*(P^n*v)) =
      (((a:ℂ)^n * (coordinates (W*v)).1), ((b:ℂ)^n * (coordinates (W*v)).2)) := by
    apply Prod.ext <;> simp only [coordinates, framed_power P W _ hW, Bool.false_eq_true, ↓reduceIte]
  have hdist {m n : ℕ} (hmn : m ≠ n) :
      ProjectiveGrid.DistinctRays (coordinates (P^m*v)) (coordinates (P^n*v)) := by
    apply distinct_coordinates_of_mul W
    rw [hcoords, hcoords]
    exact positive_diagonal_orbit_distinct a b ha hb hab _ h₀ h₁ hmn
  have hfinj : Function.Injective f := by
    intro m n he
    by_contra hmn
    exact ProjectiveGrid.chart_ne_of_distinct _ _ (hdist hmn) he
  apply (Set.infinite_range_of_injective hfinj).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨P^n*v, orthogonalState_pow_mul P hP hm hi v hv n, rfl⟩

/-- With three orthogonally available rays, finiteness rules out every
nonscalar reversible positive unary. -/
theorem positive_scalar_of_finite_orthogonal_rays {G : Library}
    (hf : (orthogonalRaySet G).Finite)
    (v : Fin 3 → UnaryState) (hv : ∀ i, OrthogonalClosureState G (v i))
    (hd : Pairwise (fun i j => ProjectiveGrid.DistinctRays (coordinates (v i)) (coordinates (v j))))
    (P : QMatrix 1) (hp : P.PosDef)
    (hm : P ∈ PhysicalFlowClosure.physicalClosure G 1)
    (hi : P⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1) :
    ∃ c : ℝ, 0 < c ∧ P = (c : ℂ) • 1 := by
  obtain ⟨W, a, b, hleft, hright, ha, hb, hdiag⟩ := positive_unary_spectral_data P hp
  have hW : W.det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hleft).ne_zero
  obtain ⟨i, hi₀, hi₁⟩ := exists_nonaxis_of_three (fun i => coordinates (W*v i))
    (fun i j hij => distinct_coordinates_mul W hW _ _ (hd hij))
  have hab : a = b := by
    by_contra hab
    exact hf.not_infinite (infinite_orthogonal_rays_of_positive_orbit P W hp.isUnit hm hi
      a b ha hb hab hdiag (v i) (hv i) hi₀ hi₁)
  refine ⟨a, ha, ?_⟩
  have he := congrArg (fun M : QMatrix 1 => W.conjTranspose * M) hdiag
  have hdiagonal : Matrix.diagonal (fun x : Bits 1 => ((if x 0 then b else a : ℝ) : ℂ)) =
      (a : ℂ) • 1 := by
    ext y x
    simp [← hab, Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiagonal] at he
  simpa only [← Matrix.mul_assoc, hleft, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, hleft, Matrix.mul_one] using he

/-- The finite-orthogonal-ray bootstrap makes every reversibly available
unary scalar-unitary, without assuming compactness or inverse native gates. -/
theorem reversible_scalarUnitary_of_finite_orthogonal_rays {G : Library}
    (hf : (orthogonalRaySet G).Finite)
    (v : Fin 3 → UnaryState) (hv : ∀ i, OrthogonalClosureState G (v i))
    (hd : Pairwise (fun i j => ProjectiveGrid.DistinctRays (coordinates (v i)) (coordinates (v j))))
    (M : QMatrix 1) (hM : IsUnit M)
    (hm : M ∈ PhysicalFlowClosure.physicalClosure G 1)
    (hi : M⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1) : IsScalarUnitary M := by
  let P := M.conjTranspose * M
  have hp : P.PosDef := positive_definite_of_gram_det P (Matrix.posSemidef_conjTranspose_mul_self _)
    (by dsimp [P]; rw [Matrix.det_mul, Matrix.det_conjTranspose]
        exact mul_ne_zero (star_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero)
          ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero)
  have hpm : P ∈ PhysicalFlowClosure.physicalClosure G 1 :=
    (PhysicalFlowClosure.physicalClosure G 1).mul_mem (rectangular_adjoint hm) hm
  have hpi : P⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
    have he : P⁻¹ = M⁻¹ * M⁻¹.conjTranspose := by
      simp [P, Matrix.mul_inv_rev, Matrix.conjTranspose_nonsing_inv]
    rw [he]
    exact (PhysicalFlowClosure.physicalClosure G 1).mul_mem hi (rectangular_adjoint hi)
  exact positive_scalar_of_finite_orthogonal_rays hf v hv hd P hp hpm hpi

end AmplitudeNorm.CoherentControl
