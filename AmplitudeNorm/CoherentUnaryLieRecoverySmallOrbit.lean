import AmplitudeNorm.CoherentUnaryLieRecoveryFiniteOrbit
import AmplitudeNorm.CoherentControlRays

/-! Finite orbits in the presence of a reversible positive filter are the two
orthogonal spectral poles. Adjoint stability then yields a common monomial
frame. The positive filter and its reversibility are explicit hypotheses. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume

def groupRayOrbit (H : Subgroup UnaryMatrixˣ) (v : Fin 2 → ℂ) : Set (Option ℂ) :=
  {q | ∃ U ∈ H, vectorChart ((U : UnaryMatrix) *ᵥ v) = q}

/-- A positive diagonal filter with distinct eigenvalues has no finite orbit
away from its two orthogonal coordinate poles. -/
theorem finite_orbit_positive_filter_axes (H : Subgroup UnaryMatrixˣ)
    (D : UnaryMatrixˣ) (hD : D ∈ H) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hd : (D : UnaryMatrix) = Matrix.diagonal ![(a : ℂ),(b : ℂ)])
    (v : Fin 2 → ℂ) (hfinite : (groupRayOrbit H v).Finite) :
    ∀ U ∈ H, ((U : UnaryMatrix) *ᵥ v) 0 = 0 ∨ ((U : UnaryMatrix) *ᵥ v) 1 = 0 := by
  intro U hU
  by_contra! hn
  let s := (U : UnaryMatrix) *ᵥ v
  let f : ℕ → Option ℂ := fun n => ProjectiveGrid.chart ((a : ℂ)^n * s 0,(b : ℂ)^n * s 1)
  have hcoord (n : ℕ) : ((D ^ n * U : UnaryMatrixˣ) : UnaryMatrix) *ᵥ v =
      ![(a : ℂ)^n * s 0,(b : ℂ)^n * s 1] := by
    rw [Units.val_mul,Units.val_pow_eq_pow_val,hd,Matrix.diagonal_pow,← Matrix.mulVec_mulVec]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, s, Matrix.mul_apply]
  have hfmem (n : ℕ) : f n ∈ groupRayOrbit H v := by
    refine ⟨D ^ n * U,H.mul_mem (H.pow_mem hD n) hU,?_⟩
    rw [hcoord]
    rfl
  have hfin : (Set.range f).Finite := hfinite.subset (by rintro _ ⟨n,rfl⟩; exact hfmem n)
  have hinj : Function.Injective f := by
    intro m n he
    by_contra hmn
    exact ProjectiveGrid.chart_ne_of_distinct _ _
      (CoherentControl.positive_diagonal_orbit_distinct a b ha hb hab (s 0,s 1) hn.1 hn.2 hmn) he
  exact (Set.infinite_range_of_injective hinj) hfin

/-- An adjoint-closed invertible group with sparse first columns is monomial.
Squaring handles the swapping case; adjoints handle a singleton fixed ray. -/
theorem monomial_of_first_column (H : Subgroup UnaryMatrixˣ)
    (hstar : ∀ U ∈ H, ∃ V ∈ H, (V : UnaryMatrix) = (U : UnaryMatrix).conjTranspose)
    (hcol : ∀ U ∈ H, (U : UnaryMatrix) 0 0 = 0 ∨ (U : UnaryMatrix) 1 0 = 0) :
    ∀ U ∈ H, ((U : UnaryMatrix) 0 1 = 0 ∧ (U : UnaryMatrix) 1 0 = 0) ∨
      ((U : UnaryMatrix) 0 0 = 0 ∧ (U : UnaryMatrix) 1 1 = 0) := by
  intro U hU
  have hdet : (U : UnaryMatrix).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit)
  rcases hcol U hU with h00 | h10
  · right
    have hprod : (U : UnaryMatrix) 0 1 * (U : UnaryMatrix) 1 0 ≠ 0 := by
      simpa [Matrix.det_fin_two,h00] using hdet
    have hsq := hcol (U * U) (H.mul_mem hU hU)
    simp only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,h00,zero_mul,mul_zero,zero_add] at hsq
    rcases hsq with hz | hz
    · exact (hprod hz).elim
    · exact ⟨h00,(mul_eq_zero.mp hz).resolve_right (mul_ne_zero_iff.mp hprod).2⟩
  · left
    obtain ⟨V,hV,he⟩ := hstar U hU
    have hh := hcol V hV
    rw [he] at hh
    simp only [Matrix.conjTranspose_apply,star_eq_zero] at hh
    rcases hh with h00 | h01
    · exact (hdet (by simp [Matrix.det_fin_two,h00,h10])).elim
    · exact ⟨h01,h10⟩

/-- Symmetric second-column version, so neither spectral pole is privileged. -/
theorem monomial_of_second_column (H : Subgroup UnaryMatrixˣ)
    (hstar : ∀ U ∈ H, ∃ V ∈ H, (V : UnaryMatrix) = (U : UnaryMatrix).conjTranspose)
    (hcol : ∀ U ∈ H, (U : UnaryMatrix) 0 1 = 0 ∨ (U : UnaryMatrix) 1 1 = 0) :
    ∀ U ∈ H, ((U : UnaryMatrix) 0 1 = 0 ∧ (U : UnaryMatrix) 1 0 = 0) ∨
      ((U : UnaryMatrix) 0 0 = 0 ∧ (U : UnaryMatrix) 1 1 = 0) := by
  intro U hU
  have hdet : (U : UnaryMatrix).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit)
  rcases hcol U hU with h01 | h11
  · left
    obtain ⟨V,hV,he⟩ := hstar U hU
    have hh := hcol V hV
    rw [he] at hh
    simp only [Matrix.conjTranspose_apply,star_eq_zero] at hh
    rcases hh with h10 | h11
    · exact ⟨h01,h10⟩
    · exact (hdet (by simp [Matrix.det_fin_two,h01,h11])).elim
  · right
    have hprod : (U : UnaryMatrix) 0 1 * (U : UnaryMatrix) 1 0 ≠ 0 := by
      simpa [Matrix.det_fin_two,h11] using hdet
    have hsq := hcol (U * U) (H.mul_mem hU hU)
    simp only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,h11,zero_mul,mul_zero,add_zero] at hsq
    rcases hsq with hz | hz
    · exact ⟨(mul_eq_zero.mp hz).resolve_right (mul_ne_zero_iff.mp hprod).1,h11⟩
    · exact (hprod (by simpa [mul_comm] using hz)).elim

/-- Strict finite-orbit interface: in a unitary eigenbasis of a reversible
positive filter, an adjoint-closed group with any nonzero finite ray orbit is
entirely diagonal or antidiagonal. This does not assert the physical contradiction
with native gates; that is a separate no-monomial-frame argument. -/
theorem finite_orbit_implies_common_monomial (H : Subgroup UnaryMatrixˣ)
    (hstar : ∀ U ∈ H, ∃ V ∈ H, (V : UnaryMatrix) = (U : UnaryMatrix).conjTranspose)
    (D : UnaryMatrixˣ) (hD : D ∈ H) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hd : (D : UnaryMatrix) = Matrix.diagonal ![(a : ℂ),(b : ℂ)])
    (v : Fin 2 → ℂ) (hv : v ≠ 0) (hfinite : (groupRayOrbit H v).Finite) :
    ∀ U ∈ H, ((U : UnaryMatrix) 0 1 = 0 ∧ (U : UnaryMatrix) 1 0 = 0) ∨
      ((U : UnaryMatrix) 0 0 = 0 ∧ (U : UnaryMatrix) 1 1 = 0) := by
  have haxis := finite_orbit_positive_filter_axes H D hD a b ha hb hab hd v hfinite
  have hvaxis : v 0 = 0 ∨ v 1 = 0 := by simpa using haxis 1 H.one_mem
  rcases hvaxis with hv0 | hv1
  · have hv1 : v 1 ≠ 0 := by intro h; apply hv; ext i; fin_cases i <;> simp [hv0,h]
    apply monomial_of_second_column H hstar
    intro U hU
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,hv0,hv1] using haxis U hU
  · have hv0 : v 0 ≠ 0 := by intro h; apply hv; ext i; fin_cases i <;> simp [hv1,h]
    apply monomial_of_first_column H hstar
    intro U hU
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,hv0,hv1] using haxis U hU

/-- The actual reversible physical group is adjoint closed, including inverses. -/
theorem physicalUnaryGroup_adjoint (G : Library) (U : UnaryMatrixˣ)
    (hU : U ∈ physicalUnaryGroup G) :
    ∃ V ∈ physicalUnaryGroup G, (V : UnaryMatrix) = (U : UnaryMatrix).conjTranspose := by
  let V : UnaryMatrixˣ :=
    { val := (U : UnaryMatrix).conjTranspose
      inv := (↑(U⁻¹) : UnaryMatrix).conjTranspose
      val_inv := by rw [← Matrix.conjTranspose_mul,Units.inv_mul]; simp
      inv_val := by rw [← Matrix.conjTranspose_mul,Units.mul_inv]; simp }
  refine ⟨V, ?_, rfl⟩
  constructor
  · change unaryToPhysical (U : UnaryMatrix).conjTranspose ∈ PhysicalFlowClosure.physicalClosure G 1
    rw [unaryToPhysical_adjoint]
    exact PhysicalTensorFlows.adjoint_mem_closure hU.1
  · change unaryToPhysical (↑(U⁻¹) : UnaryMatrix).conjTranspose ∈ PhysicalFlowClosure.physicalClosure G 1
    rw [unaryToPhysical_adjoint]
    exact PhysicalTensorFlows.adjoint_mem_closure hU.2

/-- Zero-pattern monomiality is literal preservation or interchange of the two
orthogonal coordinate spectral poles, even for nonunitary invertible matrices. -/
theorem monomial_preserves_coordinate_poles (U : UnaryMatrixˣ)
    (hmono : ((U : UnaryMatrix) 0 1 = 0 ∧ (U : UnaryMatrix) 1 0 = 0) ∨
      ((U : UnaryMatrix) 0 0 = 0 ∧ (U : UnaryMatrix) 1 1 = 0)) :
    (unaryConj U (polePlus ![0,0,1]) = polePlus ![0,0,1] ∧
      unaryConj U (poleMinus ![0,0,1]) = poleMinus ![0,0,1]) ∨
    (unaryConj U (polePlus ![0,0,1]) = poleMinus ![0,0,1] ∧
      unaryConj U (poleMinus ![0,0,1]) = polePlus ![0,0,1]) := by
  apply pauli_normalizer_preserves_pole_pair U (by simp)
  rcases hmono with ⟨h01,h10⟩ | ⟨h00,h11⟩
  · have hc : (U : UnaryMatrix) * pauli ![0,0,1] = pauli ![0,0,1] * (U : UnaryMatrix) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pauli,Matrix.mul_apply,Fin.sum_univ_two,h01,h10]
    refine ⟨1,?_⟩
    simp [unaryConj,hc,mul_assoc]
  · have hc : (U : UnaryMatrix) * pauli ![0,0,1] = -pauli ![0,0,1] * (U : UnaryMatrix) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pauli,Matrix.mul_apply,Fin.sum_univ_two,h00,h11]
    refine ⟨-1,?_⟩
    simp [unaryConj,hc,mul_assoc]

/-- Actual physical version of the finite-orbit orthogonal-pair interface.
The reversible positive diagonal filter is a genuine supplied physical element;
adjoint stability and the conclusion for all reversible elements are proved. -/
theorem physical_finite_orbit_invariant_orthogonal_pair (G : Library)
    (D : UnaryMatrixˣ) (hD : D ∈ physicalUnaryGroup G)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hd : (D : UnaryMatrix) = Matrix.diagonal ![(a : ℂ),(b : ℂ)])
    (v : Fin 2 → ℂ) (hv : v ≠ 0) (hfinite : (groupRayOrbit (physicalUnaryGroup G) v).Finite) :
    ∀ U ∈ physicalUnaryGroup G,
    ((unaryConj U (polePlus ![0,0,1]) = polePlus ![0,0,1] ∧
      unaryConj U (poleMinus ![0,0,1]) = poleMinus ![0,0,1]) ∨
    (unaryConj U (polePlus ![0,0,1]) = poleMinus ![0,0,1] ∧
      unaryConj U (poleMinus ![0,0,1]) = polePlus ![0,0,1])) := by
  have hm := finite_orbit_implies_common_monomial (physicalUnaryGroup G)
    (physicalUnaryGroup_adjoint G) D hD a b ha hb hab hd v hv hfinite
  intro U hU
  exact monomial_preserves_coordinate_poles U (hm U hU)

end AmplitudeNorm.CoherentUnaryLieRecovery
