import AmplitudeNorm.CompactRecoveryRayAxes

/-! Explicit diagonal phase coordinates for a rebased Bloch octahedron. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer CompactUnary Matrix

 theorem same_ray_of_bloch_eq (v w : ℂ × ℂ)
    (hv : ProjectiveGrid.NonzeroRay v) (hw : ProjectiveGrid.NonzeroRay w)
    (he : bloch v = bloch w) : v.1*w.2 = w.1*v.2 := by
  by_contra h
  exact distinctRays_bloch_ne v w hv hw h he

theorem bloch_unit_ratio (t : ℂ) (ht : Complex.normSq t = 1) :
    bloch (1,t) = ![t.re,t.im,0] := by
  ext i
  fin_cases i <;> simp [bloch, rayMass, blochNumerator, ht] <;> ring

theorem bloch_negative_ratio (t : ℂ) (ht : Complex.normSq t = 1) :
    bloch (1,-t) = -bloch (1,t) := by
  rw [bloch_unit_ratio t ht, bloch_unit_ratio (-t) (by simpa using ht)]
  ext i
  fin_cases i <;> simp

theorem bloch_I_ratio (t : ℂ) (ht : Complex.normSq t = 1) :
    bloch (1,Complex.I*t) = blochZ ⨯₃ bloch (1,t) := by
  have hit : Complex.normSq (Complex.I*t) = 1 := by simp [Complex.normSq_mul, ht]
  rw [bloch_unit_ratio t ht, bloch_unit_ratio (Complex.I*t) hit]
  ext i
  fin_cases i <;> simp [blochZ, cross_apply, Complex.mul_re, Complex.mul_im]

theorem bloch_negI_ratio (t : ℂ) (ht : Complex.normSq t = 1) :
    bloch (1,-(Complex.I*t)) = -(blochZ ⨯₃ bloch (1,t)) := by
  rw [bloch_negative_ratio (Complex.I*t) (by simp [Complex.normSq_mul, ht]), bloch_I_ratio t ht]

/-- Rebased octahedral rays have exactly the four equatorial phase ratios
in addition to the two computational poles. -/
theorem six_ratios_of_rebased_octahedron (t : ℂ) (ht : Complex.normSq t = 1)
    (v : ℂ × ℂ) (hv : ProjectiveGrid.NonzeroRay v)
    (ho : InAxisOctahedron blochZ (bloch (1,t)) (bloch v)) :
    v.1 = 0 ∨ v.2 = 0 ∨ ∃ k : Fin 4, v.2 = (Complex.I^k.val*t)*v.1 := by
  have rel (q : ℂ) (he : bloch v = bloch (1,q)) : v.2 = q*v.1 := by
    have h := same_ray_of_bloch_eq v (1,q) hv (Or.inl one_ne_zero) he
    simpa only [one_mul, mul_one, mul_comm] using h.symm
  rcases ho with he | he | he | he | he | he
  · right; left
    have h := rel 0 (he.trans (bloch_second_zero 1 one_ne_zero).symm)
    simpa using h
  · left
    have h := same_ray_of_bloch_eq v (0,1) hv (Or.inr one_ne_zero)
      (he.trans (bloch_first_zero 1 one_ne_zero).symm)
    simpa using h
  · exact Or.inr (Or.inr ⟨0, by simpa using rel t he⟩)
  · exact Or.inr (Or.inr ⟨2, by simpa using rel (-t) (he.trans (bloch_negative_ratio t ht).symm)⟩)
  · exact Or.inr (Or.inr ⟨1, by simpa using rel (Complex.I*t) (he.trans (bloch_I_ratio t ht).symm)⟩)
  · exact Or.inr (Or.inr ⟨3, by simpa [pow_succ] using
      (rel (-(Complex.I*t)) (he.trans (bloch_negI_ratio t ht).symm))⟩)

def ratioFrame (t : ℂ) (ht : Complex.normSq t = 1) : DiagonalUnaryFrame where
  entry b := if b then t else 1
  unit_modulus b := by
    cases b
    · simp
    · simp only [ite_true]
      rw [Complex.normSq_eq_norm_sq] at ht
      nlinarith [norm_nonneg t]

theorem ratioFrame_false (t : ℂ) (ht : Complex.normSq t = 1) (v : Bits 1 → ℂ) :
    frameVector (ratioFrame t ht) v (fun _ => false) = v (fun _ => false) := by
  simp [frameVector, ratioFrame, DiagonalUnaryFrame.tensorEntry]

theorem ratioFrame_true (t : ℂ) (ht : Complex.normSq t = 1) (v : Bits 1 → ℂ) :
    frameVector (ratioFrame t ht) v (fun _ => true) = star t * v (fun _ => true) := by
  simp [frameVector, ratioFrame, DiagonalUnaryFrame.tensorEntry]

/-- Literal normalized framed eigenstates, including arbitrary external
normalization phases, follow from the six geometric possibilities. -/
theorem framed_stabilizer_of_octahedron (t : ℂ) (ht : Complex.normSq t = 1)
    (v : Bits 1 → ℂ) (d : ℂ)
    (hn : IsNormalized (d • frameVector (ratioFrame t ht) v))
    (hv : ProjectiveGrid.NonzeroRay (v (fun _ => false),v (fun _ => true)))
    (ho : InAxisOctahedron blochZ (bloch (1,t))
      (bloch (v (fun _ => false),v (fun _ => true)))) :
    IsStabilizerState (d • frameVector (ratioFrame t ht) v) := by
  apply unary_stabilizer_of_six_rays _ hn
  obtain h | h | ⟨k,h⟩ := six_ratios_of_rebased_octahedron t ht _ hv ho
  · left
    change v (fun _ => false) = 0 at h
    simp only [Pi.smul_apply, smul_eq_mul, ratioFrame_false, h, mul_zero]
  · right; left
    change v (fun _ => true) = 0 at h
    simp only [Pi.smul_apply, smul_eq_mul, ratioFrame_true, h, mul_zero]
  · right; right
    refine ⟨k,?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ratioFrame_false, ratioFrame_true]
    have hunit : star t * t = 1 := by rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ht]; rfl
    change v (fun _ => true) = _ at h
    rw [h]
    calc
      _ = (star t*t) * (Complex.I^k.val * (d * v (fun _ => false))) := by ring
      _ = _ := by rw [hunit, one_mul]

end AmplitudeNorm.CompactRecovery
