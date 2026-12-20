import AmplitudeNorm.CompactUnaryGHZProjection

/-! Mathematical unary unitary action preserves the Bloch dot product and
transports poles-plus-equator sets. No unitary coordinate change is asserted
to be physically available. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open Matrix CompactGHZ

def vectorRay (v : Fin 2 → ℂ) : ℂ × ℂ := (v 0,v 1)

theorem vectorRay_nonzero_iff (v : Fin 2 → ℂ) : ProjectiveGrid.NonzeroRay (vectorRay v) ↔ v ≠ 0 := by
  constructor
  · intro h hz
    simpa [vectorRay,ProjectiveGrid.NonzeroRay,hz] using h
  · intro h
    by_contra! hn
    apply h
    simp only [ProjectiveGrid.NonzeroRay,vectorRay,not_or,not_not] at hn
    ext i
    fin_cases i
    · exact hn.1
    · exact hn.2

theorem unitary_mulVec_nonzero (U : QubitMatrix) (hU : IsUnitary U)
    (v : Fin 2 → ℂ) (hv : v ≠ 0) : U.mulVec v ≠ 0 := by
  intro hz
  apply hv
  calc
    v = (1 : QubitMatrix).mulVec v := (one_mulVec v).symm
    _ = (U.conjTranspose*U).mulVec v := by rw [hU.1]
    _ = U.conjTranspose.mulVec (U.mulVec v) := (mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hz,mulVec_zero]

theorem unitary_rayMass (U : QubitMatrix) (hU : IsUnitary U) (v : Fin 2 → ℂ) :
    rayMass (vectorRay (U.mulVec v)) = rayMass (vectorRay v) := by
  have h := unitary_contraction U hU v v
  have hr := congrArg Complex.re h
  simp [rayMass,vectorRay,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    Complex.mul_re,Complex.mul_im,Complex.normSq_apply] at hr ⊢
  linear_combination hr

theorem unitary_inner_pair (U : QubitMatrix) (hU : IsUnitary U) (v w : Fin 2 → ℂ) :
    star (U.mulVec v 0) * U.mulVec w 0 + star (U.mulVec v 1) * U.mulVec w 1 =
      star (v 0) * w 0 + star (v 1) * w 1 := by
  have h := unitary_contraction U hU w v
  change (∑ i, U.mulVec w i * star (U.mulVec v i)) = ∑ i, w i * star (v i) at h
  simpa only [Fin.sum_univ_two,mul_comm] using h

/-- The induced map on rays is a Bloch-sphere isometry. -/
theorem unitary_bloch_dot (U : QubitMatrix) (hU : IsUnitary U)
    (v w : Fin 2 → ℂ) (hv : v ≠ 0) (hw : w ≠ 0) :
    bloch (vectorRay (U.mulVec v)) ⬝ᵥ bloch (vectorRay (U.mulVec w)) =
      bloch (vectorRay v) ⬝ᵥ bloch (vectorRay w) := by
  have hv' := (vectorRay_nonzero_iff v).mpr hv
  have hw' := (vectorRay_nonzero_iff w).mpr hw
  have hUv := (vectorRay_nonzero_iff _).mpr (unitary_mulVec_nonzero U hU v hv)
  have hUw := (vectorRay_nonzero_iff _).mpr (unitary_mulVec_nonzero U hU w hw)
  have h₁ := blochNumerator_inner_identity (vectorRay v) (vectorRay w)
  have h₂ := blochNumerator_inner_identity (vectorRay (U.mulVec v)) (vectorRay (U.mulVec w))
  have h₃ := bloch_dot_scaled (vectorRay v) (vectorRay w) hv' hw'
  have h₄ := bloch_dot_scaled (vectorRay (U.mulVec v)) (vectorRay (U.mulVec w)) hUv hUw
  rw [unitary_rayMass U hU v,unitary_rayMass U hU w] at h₂ h₄
  have hi := unitary_inner_pair U hU v w
  change star (vectorRay (U.mulVec v)).1 * (vectorRay (U.mulVec w)).1 +
      star (vectorRay (U.mulVec v)).2 * (vectorRay (U.mulVec w)).2 = _ at hi
  rw [hi] at h₂
  have hp := mul_pos (rayMass_pos _ hv') (rayMass_pos _ hw')
  apply mul_left_cancel₀ hp.ne'
  rw [h₄,h₃]
  apply add_left_cancel (a := rayMass (vectorRay v) * rayMass (vectorRay w))
  exact h₂.trans h₁.symm

theorem unitBloch_dot_one {v w : BlochVector} (hv : UnitBloch v) (hw : UnitBloch w)
    (h : v ⬝ᵥ w = 1) : v = w := by
  have he : (v-w) ⬝ᵥ (v-w) = 0 := by
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm w v,
      show v ⬝ᵥ v = 1 from hv,show w ⬝ᵥ w = 1 from hw,h]
    norm_num
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp he)

/-- Projectively equal nonzero representatives have exactly equal Bloch vectors. -/
theorem bloch_eq_of_same_ray (v w : ℂ × ℂ)
    (hv : ProjectiveGrid.NonzeroRay v) (hw : ProjectiveGrid.NonzeroRay w)
    (he : v.1*w.2 = w.1*v.2) : bloch v = bloch w := by
  apply unitBloch_dot_one (bloch_unit v hv) (bloch_unit w hw)
  have hi := blochNumerator_det_identity v w
  have hs := bloch_dot_scaled v w hv hw
  rw [sub_eq_zero.mpr he,Complex.normSq_zero,mul_zero] at hi
  have hp := mul_pos (rayMass_pos v hv) (rayMass_pos w hw)
  nlinarith

/-- Any mathematical unitary sends an axis/equator condition to the same
condition around the transformed axis. -/
theorem unitary_bloch_axisEquator (U : QubitMatrix) (hU : IsUnitary U)
    (a v : Fin 2 → ℂ) (ha : a ≠ 0) (hv : v ≠ 0)
    (h : InAxisEquator (bloch (vectorRay a)) (bloch (vectorRay v))) :
    InAxisEquator (bloch (vectorRay (U.mulVec a))) (bloch (vectorRay (U.mulVec v))) := by
  have hUa := bloch_unit _ ((vectorRay_nonzero_iff _).mpr (unitary_mulVec_nonzero U hU a ha))
  have hUv := bloch_unit _ ((vectorRay_nonzero_iff _).mpr (unitary_mulVec_nonzero U hU v hv))
  have haa := bloch_unit _ ((vectorRay_nonzero_iff _).mpr ha)
  have hd := unitary_bloch_dot U hU v a hv ha
  refine ⟨hUv,?_⟩
  rcases h.2 with he | he | he
  · left
    apply unitBloch_dot_one hUv hUa
    rw [hd,he]
    exact haa
  · right; left
    apply (unitBloch_dot_neg_one hUa hUv)
    rw [dotProduct_comm,hd,he,neg_dotProduct,show bloch (vectorRay a) ⬝ᵥ bloch (vectorRay a) = 1 from haa]
  · right; right
    exact hd.trans he


/-- Every unit Bloch vector has a nonzero homogeneous unary representative.
The rational stereographic formula avoids selecting a square-root phase. -/
theorem exists_ray_of_unitBloch (n : BlochVector) (hn : UnitBloch n) :
    ∃ v : ℂ × ℂ, ProjectiveGrid.NonzeroRay v ∧ bloch v = n := by
  have he : n 0*n 0 + n 1*n 1 + n 2*n 2 = 1 := by
    simpa [UnitBloch,dotProduct,Fin.sum_univ_succ,add_assoc] using hn
  by_cases hz : n 2 = -1
  · have hx : n 0 = 0 := by nlinarith [sq_nonneg (n 1)]
    have hy : n 1 = 0 := by nlinarith [sq_nonneg (n 0)]
    refine ⟨(0,1),Or.inr one_ne_zero,?_⟩
    rw [bloch_first_zero 1 one_ne_zero]
    ext i
    fin_cases i <;> simp [blochZ,hx,hy,hz]
  · let v : ℂ × ℂ := (((1+n 2 : ℝ) : ℂ), (n 0 : ℂ) + (n 1 : ℂ)*Complex.I)
    have ha : 1+n 2 ≠ 0 := by intro h; exact hz (by linarith)
    have hv : ProjectiveGrid.NonzeroRay v := Or.inl (by
      change ((1+n 2 : ℝ) : ℂ) ≠ 0
      exact_mod_cast ha)
    have hm : rayMass v = 2*(1+n 2) := by
      simp [v,rayMass,Complex.normSq_apply]
      nlinarith
    have hnum : blochNumerator v = (2*(1+n 2)) • n := by
      ext i
      fin_cases i <;>
        simp [v,blochNumerator,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
      · ring
      · ring
      · nlinarith
    refine ⟨v,hv,?_⟩
    rw [bloch,hm,hnum,smul_smul,inv_mul_cancel₀ (mul_ne_zero (by norm_num) ha),one_smul]

end AmplitudeNorm.CompactUnary
