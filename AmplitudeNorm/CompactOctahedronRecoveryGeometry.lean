import AmplitudeNorm.CompactUnaryFixedAxisFrame

/-! Rebase a Bloch octahedron using actual computational and coherent rays.
The result is coordinate geometry, not availability of a frame gate. -/
noncomputable section
namespace AmplitudeNorm.CompactOctahedronRecovery
open Matrix CompactUnary

theorem cross_unit {n m : BlochVector} (hn : UnitBloch n) (hm : UnitBloch m)
    (hnm : n ⬝ᵥ m = 0) : UnitBloch (n ⨯₃ m) := by
  unfold UnitBloch
  rw [cross_dot_cross, show n ⬝ᵥ n = 1 from hn, show m ⬝ᵥ m = 1 from hm, hnm]
  simp

theorem octahedron_unit {n m r : BlochVector} (hn : UnitBloch n) (hm : UnitBloch m)
    (hnm : n ⬝ᵥ m = 0) (hr : InAxisOctahedron n m r) : UnitBloch r := by
  have hc := cross_unit hn hm hnm
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa only [UnitBloch, neg_dotProduct, dotProduct_neg, neg_neg] using
      (by first | exact hn | exact hm | exact hc)

theorem octahedron_dot_trichotomy {n m r s : BlochVector}
    (hn : UnitBloch n) (hm : UnitBloch m) (hnm : n ⬝ᵥ m = 0)
    (hr : InAxisOctahedron n m r) (hs : InAxisOctahedron n m s) :
    r ⬝ᵥ s = 1 ∨ r ⬝ᵥ s = 0 ∨ r ⬝ᵥ s = -1 := by
  have hnn : n ⬝ᵥ n = 1 := hn
  have hmm : m ⬝ᵥ m = 1 := hm
  have hmn : m ⬝ᵥ n = 0 := by rw [dotProduct_comm]; exact hnm
  have hcn : (n ⨯₃ m) ⬝ᵥ n = 0 := by rw [dotProduct_comm]; exact dot_self_cross n m
  have hcm : (n ⨯₃ m) ⬝ᵥ m = 0 := by rw [dotProduct_comm]; exact dot_cross_self n m
  have hcc : (n ⨯₃ m) ⬝ᵥ (n ⨯₃ m) = 1 := cross_unit hn hm hnm
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [neg_dotProduct, dotProduct_neg, neg_neg, hnn, hmm, hnm, hmn, hcn, hcm, hcc,
      dot_self_cross, dot_cross_self] <;> norm_num

theorem octahedron_distinct_axes_orthogonal {n m r s : BlochVector}
    (hn : UnitBloch n) (hm : UnitBloch m) (hnm : n ⬝ᵥ m = 0)
    (hr : InAxisOctahedron n m r) (hs : InAxisOctahedron n m s)
    (hne : s ≠ r) (hneg : s ≠ -r) : r ⬝ᵥ s = 0 := by
  have hru := octahedron_unit hn hm hnm hr
  have hsu := octahedron_unit hn hm hnm hs
  rcases octahedron_dot_trichotomy hn hm hnm hr hs with h | h | h
  · exact (hne (unitBloch_dot_one hru hsu h).symm).elim
  · exact h
  · exact (hneg (unitBloch_dot_neg_one hru hsu h)).elim

/-- Any two distinct unoriented axes of an octahedron generate that same
octahedron. In particular the actual Z axis and one coherent seed suffice. -/
theorem octahedron_rebase {n m z s r : BlochVector}
    (hn : UnitBloch n) (hm : UnitBloch m) (hnm : n ⬝ᵥ m = 0)
    (hz : InAxisOctahedron n m z) (hs : InAxisOctahedron n m s)
    (hsz : s ≠ z) (hsz' : s ≠ -z) (hr : InAxisOctahedron n m r) :
    InAxisOctahedron z s r := by
  by_cases hz0 : r = z
  · exact Or.inl hz0
  by_cases hz1 : r = -z
  · exact Or.inr (Or.inl hz1)
  by_cases hs0 : r = s
  · exact Or.inr (Or.inr (Or.inl hs0))
  by_cases hs1 : r = -s
  · exact Or.inr (Or.inr (Or.inr (Or.inl hs1)))
  have hzu := octahedron_unit hn hm hnm hz
  have hsu := octahedron_unit hn hm hnm hs
  have hru := octahedron_unit hn hm hnm hr
  have hzs := octahedron_distinct_axes_orthogonal hn hm hnm hz hs hsz hsz'
  have hzr := octahedron_distinct_axes_orthogonal hn hm hnm hz hr hz0 hz1
  have hsr := octahedron_distinct_axes_orthogonal hn hm hnm hs hr hs0 hs1
  have hc := unit_common_perpendiculars_antipodal hzu hsu (cross_unit hzu hsu hzs) hru
    hsz hsz' (by rw [dotProduct_comm]; exact dot_self_cross z s)
    (by rw [dotProduct_comm]; exact dot_cross_self z s)
    (by rwa [dotProduct_comm]) (by rwa [dotProduct_comm])
  exact Or.inr (Or.inr (Or.inr (Or.inr hc)))

theorem balanced_of_bloch_equator (v : ℂ × ℂ) (hv : ProjectiveGrid.NonzeroRay v)
    (h : blochZ ⬝ᵥ bloch v = 0) : Complex.normSq v.1 = Complex.normSq v.2 := by
  have he := bloch_dot_scaled (1,0) v (Or.inl one_ne_zero) hv
  rw [bloch_second_zero 1 one_ne_zero, h, mul_zero] at he
  simp [blochNumerator, vec3_dotProduct] at he
  linarith

/-- A coherent point in an octahedron containing the computational poles
has balanced amplitudes. This is what makes its algebraic phase unitary. -/
theorem coherent_octahedron_balanced {n m : BlochVector}
    (hn : UnitBloch n) (hm : UnitBloch m) (hnm : n ⬝ᵥ m = 0)
    (hz : InAxisOctahedron n m blochZ) (v : ℂ × ℂ)
    (h0 : v.1 ≠ 0) (h1 : v.2 ≠ 0) (hv : InAxisOctahedron n m (bloch v)) :
    Complex.normSq v.1 = Complex.normSq v.2 := by
  have hnz : ProjectiveGrid.NonzeroRay v := Or.inl h0
  have hne : bloch v ≠ blochZ := by
    have hh := distinctRays_bloch_ne v (1,0) hnz (Or.inl one_ne_zero)
      (by simpa [ProjectiveGrid.DistinctRays] using Ne.symm h1)
    simpa only [bloch_second_zero 1 one_ne_zero] using hh
  have hneg : bloch v ≠ -blochZ := by
    have hh := distinctRays_bloch_ne v (0,1) hnz (Or.inr one_ne_zero)
      (by simpa [ProjectiveGrid.DistinctRays] using h0)
    simpa only [bloch_first_zero 1 one_ne_zero] using hh
  exact balanced_of_bloch_equator v hnz
    (octahedron_distinct_axes_orthogonal hn hm hnm hz hv hne hneg)

end AmplitudeNorm.CompactOctahedronRecovery
