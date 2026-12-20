import AmplitudeNorm.CompactUnaryAxisGeometry
import AmplitudeNorm.CompactUnaryRays
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Explicit Bloch coordinates of actual projective unary representatives.
Nonzero rays give unit vectors, distinct rays give distinct vectors, and
orthogonal rays give antipodal vectors. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open Matrix

def rayMass (v : ℂ × ℂ) : ℝ := Complex.normSq v.1 + Complex.normSq v.2

def blochNumerator (v : ℂ × ℂ) : BlochVector :=
  ![2 * (star v.1 * v.2).re, 2 * (star v.1 * v.2).im,
    Complex.normSq v.1 - Complex.normSq v.2]

def bloch (v : ℂ × ℂ) : BlochVector := (rayMass v)⁻¹ • blochNumerator v

def blochZ : BlochVector := ![0,0,1]

theorem rayMass_pos (v : ℂ × ℂ) (hv : ProjectiveGrid.NonzeroRay v) : 0 < rayMass v := by
  rcases hv with h | h
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h)

theorem blochNumerator_norm (v : ℂ × ℂ) :
    blochNumerator v ⬝ᵥ blochNumerator v = rayMass v * rayMass v := by
  simp [blochNumerator, rayMass, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

theorem bloch_unit (v : ℂ × ℂ) (hv : ProjectiveGrid.NonzeroRay v) : UnitBloch (bloch v) := by
  have hm := (rayMass_pos v hv).ne'
  rw [UnitBloch, bloch, smul_dotProduct, dotProduct_smul, blochNumerator_norm]
  simp only [smul_eq_mul]
  field_simp

theorem blochNumerator_det_identity (v w : ℂ × ℂ) :
    rayMass v * rayMass w - blochNumerator v ⬝ᵥ blochNumerator w =
      2 * Complex.normSq (v.1 * w.2 - w.1 * v.2) := by
  simp [blochNumerator, rayMass, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

theorem blochNumerator_inner_identity (v w : ℂ × ℂ) :
    rayMass v * rayMass w + blochNumerator v ⬝ᵥ blochNumerator w =
      2 * Complex.normSq (star v.1 * w.1 + star v.2 * w.2) := by
  simp [blochNumerator, rayMass, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]
  ring

theorem bloch_dot_scaled (v w : ℂ × ℂ)
    (hv : ProjectiveGrid.NonzeroRay v) (hw : ProjectiveGrid.NonzeroRay w) :
    rayMass v * rayMass w * (bloch v ⬝ᵥ bloch w) = blochNumerator v ⬝ᵥ blochNumerator w := by
  have hm := (rayMass_pos v hv).ne'
  have hn := (rayMass_pos w hw).ne'
  rw [bloch, bloch, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  field_simp

theorem distinctRays_bloch_ne (v w : ℂ × ℂ)
    (hv : ProjectiveGrid.NonzeroRay v) (hw : ProjectiveGrid.NonzeroRay w)
    (hd : ProjectiveGrid.DistinctRays v w) : bloch v ≠ bloch w := by
  intro he
  have hi := blochNumerator_det_identity v w
  have hs := bloch_dot_scaled v w hv hw
  rw [he, show bloch w ⬝ᵥ bloch w = 1 from bloch_unit w hw, mul_one] at hs
  have hz : Complex.normSq (v.1 * w.2 - w.1 * v.2) = 0 := by linarith
  exact hd (sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz))

theorem unitBloch_dot_neg_one {v w : BlochVector} (hv : UnitBloch v) (hw : UnitBloch w)
    (h : v ⬝ᵥ w = -1) : w = -v := by
  have he : (v+w) ⬝ᵥ (v+w) = 0 := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm w v,
      show v ⬝ᵥ v = 1 from hv, show w ⬝ᵥ w = 1 from hw,h]
    norm_num
  have hz : v+w = 0 := dotProduct_self_eq_zero.mp he
  exact eq_neg_of_add_eq_zero_right hz

/-- Orthogonality of representatives becomes antipodality on the unit sphere. -/
theorem orthogonal_bloch_antipodal (v w : ℂ × ℂ)
    (hv : ProjectiveGrid.NonzeroRay v) (hw : ProjectiveGrid.NonzeroRay w)
    (horth : star v.1 * w.1 + star v.2 * w.2 = 0) : bloch w = -bloch v := by
  apply unitBloch_dot_neg_one (bloch_unit v hv) (bloch_unit w hw)
  have hi := blochNumerator_inner_identity v w
  have hs := bloch_dot_scaled v w hv hw
  rw [horth, Complex.normSq_zero, mul_zero] at hi
  have hpos := mul_pos (rayMass_pos v hv) (rayMass_pos w hw)
  nlinarith

/-- The standard Z axis is a unit Bloch vector. -/
theorem blochZ_unit : UnitBloch blochZ := by norm_num [UnitBloch,blochZ,vec3_dotProduct]

theorem bloch_second_zero (a : ℂ) (ha : a ≠ 0) : bloch (a,0) = blochZ := by
  have hn := (Complex.normSq_pos.mpr ha).ne'
  ext i
  fin_cases i <;> simp [bloch,blochNumerator,rayMass,blochZ,hn]

theorem bloch_first_zero (b : ℂ) (hb : b ≠ 0) : bloch (0,b) = -blochZ := by
  have hn := (Complex.normSq_pos.mpr hb).ne'
  ext i
  fin_cases i <;> simp [bloch,blochNumerator,rayMass,blochZ,hn]

/-- Axis-or-equal-amplitude coordinates are exactly the geometric condition
needed after projecting a GHZ resource. -/
theorem bloch_axis_or_equator (v : ℂ × ℂ) (hv : ProjectiveGrid.NonzeroRay v)
    (h : v.1 = 0 ∨ v.2 = 0 ∨ Complex.normSq v.1 = Complex.normSq v.2) :
    InAxisEquator blochZ (bloch v) := by
  refine ⟨bloch_unit v hv,?_⟩
  rcases h with h | h | h
  · right; left
    have hb : v.2 ≠ 0 := hv.resolve_left (not_not.mpr h)
    rw [show v = (0,v.2) from Prod.ext h rfl]
    exact bloch_first_zero _ hb
  · left
    have ha : v.1 ≠ 0 := hv.resolve_right (not_not.mpr h)
    rw [show v = (v.1,0) from Prod.ext rfl h]
    exact bloch_second_zero _ ha
  · right; right
    simp [bloch,blochNumerator,blochZ,h]

end AmplitudeNorm.CompactUnary
