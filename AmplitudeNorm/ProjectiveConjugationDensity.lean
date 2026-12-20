import AmplitudeNorm.ProjectiveClosure

/-! Coordinate changes preserve projective special-linear density.
This is a mathematical change of representation, not a physical gate. -/
namespace AmplitudeNorm.ProjectiveConjugationDensity
open scoped MatrixGroups
open ProjectiveClosure
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  [TopologicalSpace K] [IsTopologicalRing K]

/-- Conjugating an SL element by any GL element remains in SL. -/
noncomputable def conjugateSL (P : GL ι K) (Q : Matrix.SpecialLinearGroup ι K) :
    Matrix.SpecialLinearGroup ι K :=
  Matrix.SpecialLinearGroup.toGLKerEquiv.symm
    ⟨P * Matrix.SpecialLinearGroup.toGL Q * P⁻¹, by
      change Matrix.GeneralLinearGroup.det _ = 1
      simp [map_mul, map_inv]⟩

omit [TopologicalSpace K] [IsTopologicalRing K] in
theorem conjugateSL_toGL (P : GL ι K) (Q : Matrix.SpecialLinearGroup ι K) :
    Matrix.SpecialLinearGroup.toGL (conjugateSL P Q) =
      P * Matrix.SpecialLinearGroup.toGL Q * P⁻¹ := by
  apply Units.ext
  rfl

/-- The forward and reverse projective coordinate maps are continuous. -/
theorem continuous_conjugate (P : GL ι K) :
    Continuous (fun q : PGL(ι,K) => Matrix.ProjGenLinGroup.mk P⁻¹ * q * Matrix.ProjGenLinGroup.mk P) := by
  let : IsTopologicalGroup PGL(ι,K) :=
    inferInstanceAs (IsTopologicalGroup (GL ι K ⧸ Subgroup.center (GL ι K)))
  exact (continuous_const.mul continuous_id).mul continuous_const

/-- Actual projective SL density of S implies the same density of P⁻¹ S P.
It applies over both real and complex fields with their ordinary topologies. -/
theorem conjugated_density (P : GL ι K) (S : Set (GL ι K))
    (hS : ∀ Q : Matrix.SpecialLinearGroup ι K,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S)) :
    ∀ Q : Matrix.SpecialLinearGroup ι K,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' ((fun A => P⁻¹ * A * P) '' S)) := by
  intro Q
  let f : PGL(ι,K) → PGL(ι,K) :=
    fun q => Matrix.ProjGenLinGroup.mk P⁻¹ * q * Matrix.ProjGenLinGroup.mk P
  have h := mem_closure_image (continuous_conjugate P).continuousAt (hS (conjugateSL P Q))
  have he : f (conjugateSL P Q).toPGL = Q.toPGL := by
    change Matrix.ProjGenLinGroup.mk P⁻¹ *
      Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL (conjugateSL P Q)) *
      Matrix.ProjGenLinGroup.mk P = _
    rw [conjugateSL_toGL]
    simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    rfl
  change f (conjugateSL P Q).toPGL ∈ closure (f '' (Matrix.ProjGenLinGroup.mk '' S)) at h
  rw [he] at h
  apply (closure_mono ?_) h
  rintro q ⟨q', ⟨A,hA,rfl⟩, rfl⟩
  refine ⟨P⁻¹ * A * P, ⟨A,hA,rfl⟩, ?_⟩
  simp only [f, map_mul]

end AmplitudeNorm.ProjectiveConjugationDensity
