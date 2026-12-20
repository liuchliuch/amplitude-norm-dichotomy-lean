import AmplitudeNorm.CoherentRealFrameRecoveryCircle
import AmplitudeNorm.RealComplexControlIntegration

/-! Explicit real special-linear transport on each nonreal affine half-plane.
The matrices are semantic group elements, not new physical gates. -/
noncomputable section
namespace AmplitudeNorm.CoherentRealFrameRecovery
open Matrix
open scoped Topology

/-- Positive imaginary-part ratio gives an explicit real SL transport. -/
theorem realSL_affine_transport (z w : ℂ) (hz : z.im ≠ 0)
    (hw : 0 < w.im/z.im) :
    ∃ g : SpecialLinearGroup (Fin 2) ℝ, ∃ c : ℂ, c ≠ 0 ∧
      ((g : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).mulVec ![1,z] = c • ![1,w] := by
  let a : ℝ := Real.sqrt (w.im/z.im)
  have ha : a ≠ 0 := Real.sqrt_ne_zero'.mpr hw
  have ha2 : a*a=w.im/z.im := by simpa [a,pow_two] using Real.sq_sqrt hw.le
  let b : ℝ := (w.re-a*a*z.re)/a
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a⁻¹,0;b,a]
  have hdet : M.det=1 := by simp [M,Matrix.det_fin_two,ha]
  refine ⟨⟨M,hdet⟩,(a⁻¹ : ℝ),by exact_mod_cast inv_ne_zero ha,?_⟩
  have hab : a*b=w.re-a*a*z.re := by dsimp [b]; field_simp
  have him : a*a*z.im=w.im := by rw [ha2]; field_simp
  ext i
  fin_cases i
  · simp [M,Matrix.mulVec, dotProduct,Fin.sum_univ_two]
  · simp only [M,SpecialLinearGroup.coe_mk,Matrix.mulVec, dotProduct,Fin.sum_univ_two,
      Matrix.map_apply,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const,Matrix.cons_val_fin_one,Matrix.cons_val_succ,mul_one,Pi.smul_apply,smul_eq_mul]
    change (b : ℂ)+(a : ℂ)*z=(a⁻¹ : ℝ)*w
    apply Complex.ext
    · simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero]
      apply (mul_left_cancel₀ ha)
      calc
        a*(b+a*z.re)=w.re := by nlinarith [hab]
        _ = a*(a⁻¹*w.re) := by simp [← mul_assoc,ha]
    · simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,zero_mul,add_zero,zero_add]
      apply (mul_left_cancel₀ ha)
      calc
        a*(a*z.im)=w.im := by nlinarith [him]
        _ = a*(a⁻¹*w.im) := by simp [← mul_assoc,ha]

/-- Every nonreal affine ray has an entire complex neighborhood in its real
SL orbit. No holomorphic open-map theorem is needed. -/
theorem eventually_realSL_affine_transport (z : ℂ) (hz : z.im ≠ 0) :
    ∀ᶠ w : ℂ in 𝓝 z, ∃ g : SpecialLinearGroup (Fin 2) ℝ, ∃ c : ℂ, c ≠ 0 ∧
      ((g : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).mulVec ![1,z] = c • ![1,w] := by
  have hcont : ContinuousAt (fun w : ℂ => w.im/z.im) z := by fun_prop
  have hpos : 0 < z.im/z.im := by simp [hz]
  filter_upwards [hcont.eventually (Ioi_mem_nhds hpos)] with w hw
  exact realSL_affine_transport z w hz hw

/-- Scalar saturation and real SL invariance turn the explicit orbit into
local availability. These are the exact upstream fields needed from the framed
physical unary preparation closure. -/
theorem nonreal_ray_local_availability (R : Set (Fin 2 → ℂ))
    (hscale : ∀ v∈R, ∀ c : ℂ, c ≠ 0 → c • v ∈ R)
    (haction : ∀ g : SpecialLinearGroup (Fin 2) ℝ, ∀ v∈R,
      ((g : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).mulVec v ∈ R)
    (z : ℂ) (hz : z.im ≠ 0) (hprep : ![1,z]∈R) :
    ∀ᶠ w : ℂ in 𝓝 z, ![1,w]∈R := by
  filter_upwards [eventually_realSL_affine_transport z hz] with w hw
  obtain ⟨g,c,hc,he⟩ := hw
  have hh := haction g _ hprep
  rw [he] at hh
  simpa [smul_smul,← mul_assoc,inv_mul_cancel₀ hc,one_mul] using hscale _ hh c⁻¹ (inv_ne_zero hc)

end AmplitudeNorm.CoherentRealFrameRecovery
