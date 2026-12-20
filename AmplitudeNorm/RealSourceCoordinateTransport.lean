import AmplitudeNorm.ActualSectorCompilerCoordinates
import AmplitudeNorm.RealProjectiveSource

/-! Real projective source density survives exact finite coordinate reindexing,
while retaining the same actual complex matrix and algebraic normalizer. -/
noncomputable section
namespace AmplitudeNorm.ActualSectorCompilerSource
open scoped MatrixGroups Matrix.Norms.L2Operator
open Matrix RealProjectiveSource
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

 theorem coordinate_real_source (e : α ≃ ι) (A : Submonoid (Matrix ι ι ℂ))
    {R : Matrix ι ι ℝ} (hR : R ∈ realSource A) :
    R.submatrix e e ∈ realSource (coordinateSource e A) := by
  obtain ⟨M,hM,c,hc,hca,he⟩ := hR
  refine ⟨coordinateMap e M,⟨M,hM,rfl⟩,c,hc,hca,?_⟩
  ext i j
  exact congrArg (fun N : Matrix ι ι ℂ => N (e i) (e j)) he

 theorem real_projective_closure (S : Set (GL α ℝ)) (Q : GL α ℝ)
    (hQ : (Q : Matrix α α ℝ) ∈ closure {M : Matrix α α ℝ |
      ∃ U ∈ S, ∃c : ℝ, c ≠ 0 ∧ M=c • (U : Matrix α α ℝ)}) :
    ProjGenLinGroup.mk Q ∈ closure (ProjGenLinGroup.mk '' S) := by
  have hunit : Q ∈ closure {V : GL α ℝ | ∃U ∈ S, ∃c : ℝ, c ≠ 0 ∧
      (V : Matrix α α ℝ)=c • (U : Matrix α α ℝ)} :=
    Units.isOpenMap_val.preimage_closure_subset_closure_preimage hQ
  have h := image_closure_subset_closure_image
    (show Continuous (ProjGenLinGroup.mk : GL α ℝ → PGL(α,ℝ)) from QuotientGroup.continuous_mk)
    (Set.mem_image_of_mem _ hunit)
  apply closure_mono ?_ h
  rintro _ ⟨V,⟨U,hU,c,hc,he⟩,rfl⟩
  refine ⟨U,hU,ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨Units.mk0 c hc,?_⟩⟩
  apply Units.ext
  rw [he]
  ext i j
  simp [GeneralLinearGroup.coe_scalar,Matrix.mul_diagonal,mul_comm]

 theorem coordinate_real_density (e : α ≃ ι) (A : Submonoid (Matrix ι ι ℂ))
    (hdense : ∀Q : SpecialLinearGroup ι ℝ, Q.toPGL ∈ closure
      (ProjGenLinGroup.mk '' (realUnits A : Set (GL ι ℝ)))) :
    ∀Q : SpecialLinearGroup α ℝ, Q.toPGL ∈ closure
      (ProjGenLinGroup.mk '' (realUnits (coordinateSource e A) : Set (GL α ℝ))) := by
  intro Q
  let V : SpecialLinearGroup ι ℝ :=
    ⟨(Q : Matrix α α ℝ).submatrix e.symm e.symm,by rw [Matrix.det_submatrix_equiv_self]; exact Q.property⟩
  have hv := ProjectiveClosure.matrix_closure_scalar_saturation (realUnits A : Set (GL ι ℝ))
    (SpecialLinearGroup.toGL V) (hdense V)
  have hc : Continuous (fun M : Matrix ι ι ℝ => M.submatrix e e) := by fun_prop
  have hm := image_closure_subset_closure_image hc
    (Set.mem_image_of_mem (fun M : Matrix ι ι ℝ => M.submatrix e e) hv)
  apply real_projective_closure
  have hval : ((SpecialLinearGroup.toGL V : Matrix ι ι ℝ).submatrix e e) = (Q : Matrix α α ℝ) := by
    ext i j
    change (Q : Matrix α α ℝ) (e.symm (e i)) (e.symm (e j))=(Q : Matrix α α ℝ) i j
    simp
  rw [hval] at hm
  apply closure_mono ?_ hm
  rintro _ ⟨M,⟨U,hU,c,hc,he⟩,rfl⟩
  let W : GL α ℝ := Units.map (Matrix.reindexRingEquiv ℝ e.symm).toMonoidHom U
  have hw : (W : Matrix α α ℝ)=(U : Matrix ι ι ℝ).submatrix e e := rfl
  refine ⟨W,?_,c,hc,?_⟩
  · change (W : Matrix α α ℝ) ∈ realSource (coordinateSource e A)
    rw [hw]
    exact coordinate_real_source e A hU
  · rw [←he,hw]
    rfl

end AmplitudeNorm.ActualSectorCompilerSource
