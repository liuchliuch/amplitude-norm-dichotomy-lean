import AmplitudeNorm.CoherentUnaryLieRecoveryOrbitAccumulation

/-! Finite-orbit arguments in a semantic unitary spectral frame. The frame is
an arbitrary coordinate change, not an assumed physical operation. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume

def chartRepresentative : Option ℂ → Fin 2 → ℂ
  | none => ![0,1]
  | some z => ![1,z]

def chartAction (W : UnaryMatrix) (q : Option ℂ) : Option ℂ :=
  vectorChart (W *ᵥ chartRepresentative q)

theorem chartRepresentative_ne_zero (q : Option ℂ) : chartRepresentative q ≠ 0 := by
  cases q with
  | none => intro h; have := congrFun h 1; simp [chartRepresentative] at this
  | some z => intro h; have := congrFun h 0; simp [chartRepresentative] at this

theorem chartRepresentative_collinear (v : Fin 2 → ℂ) :
    v 0 * chartRepresentative (vectorChart v) 1 =
      chartRepresentative (vectorChart v) 0 * v 1 := by
  by_cases h : v 0 = 0
  · simp [vectorChart,ProjectiveGrid.chart,h,chartRepresentative]
  · simp [vectorChart,ProjectiveGrid.chart,h,chartRepresentative,mul_div_cancel₀,field]

theorem chartAction_vectorChart (W : UnaryMatrixˣ) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    chartAction (W : UnaryMatrix) (vectorChart v) = vectorChart ((W : UnaryMatrix) *ᵥ v) := by
  apply (vectorChart_eq_of_collinear (unit_mulVec_ne_zero W hv)
    (unit_mulVec_ne_zero W (chartRepresentative_ne_zero _)) ?_).symm
  apply sub_eq_zero.mp
  rw [wedge_mulVec, sub_eq_zero.mpr (chartRepresentative_collinear v),mul_zero]

/-- The ray orbit in the new coordinates is exactly the image of the old orbit
under the induced chart action. This uses charts only as set labels. -/
theorem conjugated_groupRayOrbit (H : Subgroup UnaryMatrixˣ) (W : UnaryMatrixˣ)
    (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    groupRayOrbit (H.map (MulAut.conj W).toMonoidHom) ((W : UnaryMatrix) *ᵥ v) =
      chartAction (W : UnaryMatrix) '' groupRayOrbit H v := by
  ext q
  constructor
  · rintro ⟨U,hU,rfl⟩
    obtain ⟨V,hV,rfl⟩ := hU
    refine ⟨vectorChart ((V : UnaryMatrix) *ᵥ v),⟨V,hV,rfl⟩,?_⟩
    rw [chartAction_vectorChart W (unit_mulVec_ne_zero V hv)]
    congr 1
    simp [MulAut.conj_apply,Matrix.mulVec_mulVec,mul_assoc]
  · rintro ⟨q,⟨V,hV,rfl⟩,rfl⟩
    refine ⟨MulAut.conj W V,⟨V,hV,rfl⟩,?_⟩
    rw [chartAction_vectorChart W (unit_mulVec_ne_zero V hv)]
    congr 1
    simp [MulAut.conj_apply,Matrix.mulVec_mulVec,mul_assoc]

/-- Adjoint closure is preserved by unitary coordinate conjugation. -/
theorem conjugated_group_adjoint (H : Subgroup UnaryMatrixˣ)
    (hstar : ∀ U ∈ H, ∃ V ∈ H, (V : UnaryMatrix) = (U : UnaryMatrix).conjTranspose)
    (W : UnaryMatrixˣ) (hW : (↑(W⁻¹) : UnaryMatrix) = (W : UnaryMatrix).conjTranspose) :
    ∀ U ∈ H.map (MulAut.conj W).toMonoidHom,
      ∃ V ∈ H.map (MulAut.conj W).toMonoidHom,
        (V : UnaryMatrix) = (U : UnaryMatrix).conjTranspose := by
  rintro U ⟨U,hU,rfl⟩
  obtain ⟨V,hV,hVstar⟩ := hstar U hU
  refine ⟨MulAut.conj W V,⟨V,hV,rfl⟩,?_⟩
  simp [MulAut.conj_apply,Units.val_mul,hW,hVstar,Matrix.conjTranspose_mul,mul_assoc]

/-- A reversible positive filter in any semantic unitary frame forces finite
orbits to give a common monomial zero pattern in that same frame. No physical
availability of the diagonalizing unitary is asserted or needed. -/
theorem physical_finite_orbit_monomial_in_spectral_frame (G : Library)
    (W : UnaryMatrixˣ) (hW : (↑(W⁻¹) : UnaryMatrix) = (W : UnaryMatrix).conjTranspose)
    (D : UnaryMatrixˣ) (hD : D ∈ physicalUnaryGroup G)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hd : unaryConj W (D : UnaryMatrix) = Matrix.diagonal ![(a : ℂ),(b : ℂ)])
    (v : Fin 2 → ℂ) (hv : v ≠ 0) (hf : (groupRayOrbit (physicalUnaryGroup G) v).Finite) :
    ∀ U ∈ physicalUnaryGroup G,
      ((unaryConj W (U : UnaryMatrix)) 0 1 = 0 ∧
        (unaryConj W (U : UnaryMatrix)) 1 0 = 0) ∨
      ((unaryConj W (U : UnaryMatrix)) 0 0 = 0 ∧
        (unaryConj W (U : UnaryMatrix)) 1 1 = 0) := by
  have hfc : (groupRayOrbit ((physicalUnaryGroup G).map (MulAut.conj W).toMonoidHom)
      ((W : UnaryMatrix) *ᵥ v)).Finite := by
    rw [conjugated_groupRayOrbit _ W v hv]
    exact hf.image _
  have hm := finite_orbit_implies_common_monomial
    ((physicalUnaryGroup G).map (MulAut.conj W).toMonoidHom)
    (conjugated_group_adjoint _ (physicalUnaryGroup_adjoint G) W hW)
    (MulAut.conj W D) ⟨D,hD,rfl⟩ a b ha hb hab hd
    ((W : UnaryMatrix) *ᵥ v) (unit_mulVec_ne_zero W hv) hfc
  intro U hU
  exact hm (MulAut.conj W U) ⟨U,hU,rfl⟩

/-- The no-finite-orbit criterion in the actual spectral frame, with no
assumption that the frame itself is a physically available gate. -/
theorem physical_all_orbits_infinite_in_spectral_frame (G : Library)
    (W : UnaryMatrixˣ) (hW : (↑(W⁻¹) : UnaryMatrix) = (W : UnaryMatrix).conjTranspose)
    (D : UnaryMatrixˣ) (hD : D ∈ physicalUnaryGroup G)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hd : unaryConj W (D : UnaryMatrix) = Matrix.diagonal ![(a : ℂ),(b : ℂ)])
    (V : UnaryMatrixˣ) (hV : V ∈ physicalUnaryGroup G)
    (hVnon : ¬ (((unaryConj W (V : UnaryMatrix)) 0 1 = 0 ∧
        (unaryConj W (V : UnaryMatrix)) 1 0 = 0) ∨
      ((unaryConj W (V : UnaryMatrix)) 0 0 = 0 ∧
        (unaryConj W (V : UnaryMatrix)) 1 1 = 0))) :
    ∀ r : Fin 2 → ℂ, r ≠ 0 → (groupRayOrbit (physicalUnaryGroup G) r).Infinite := by
  intro r hr hf
  exact hVnon (physical_finite_orbit_monomial_in_spectral_frame G W hW D hD
    a b ha hb hab hd r hr hf V hV)

end AmplitudeNorm.CoherentUnaryLieRecovery
