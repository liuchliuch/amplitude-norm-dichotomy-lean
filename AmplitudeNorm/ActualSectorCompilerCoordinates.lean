import AmplitudeNorm.ActualSectorCompilerSource

/-! Exact coordinate transport of the actual sector alphabet to the compiler's
Option(Fin n) chart types. -/
noncomputable section
namespace AmplitudeNorm.ActualSectorCompilerSource
open scoped MatrixGroups Matrix.Norms.L2Operator
open Matrix PhysicalRestrictionClosure
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- This is only reindexing, never a physical wire permutation. -/
def coordinateMap (e : α ≃ ι) : Matrix ι ι ℂ →+* Matrix α α ℂ :=
  (Matrix.reindexRingEquiv ℂ e.symm).toRingHom

@[simp] theorem coordinateMap_apply (e : α ≃ ι) (M : Matrix ι ι ℂ) (i j : α) :
    coordinateMap e M i j=M (e i) (e j) := rfl

@[simp] theorem coordinateMap_eq_submatrix (e : α ≃ ι) (M : Matrix ι ι ℂ) :
    coordinateMap e M=M.submatrix e e := rfl

theorem coordinateMap_continuous (e : α ≃ ι) : Continuous (coordinateMap e) := by
  change Continuous (fun M : Matrix ι ι ℂ => M.submatrix e e)
  fun_prop

@[simp] theorem coordinateMap_smul (e : α ≃ ι) (c : ℂ) (M : Matrix ι ι ℂ) :
    coordinateMap e (c • M)=c • coordinateMap e M := rfl

def coordinateSource (e : α ≃ ι) (A : Submonoid (Matrix ι ι ℂ)) :
    Submonoid (Matrix α α ℂ) := A.map (coordinateMap e).toMonoidHom

theorem coordinate_closure (e : α ≃ ι) (A : Submonoid (Matrix ι ι ℂ))
    {M : Matrix ι ι ℂ} (hM : M ∈ closure (scalarSaturation A)) :
    coordinateMap e M ∈ closure (scalarSaturation (coordinateSource e A)) := by
  have h := image_closure_subset_closure_image (coordinateMap_continuous e)
    (Set.mem_image_of_mem (coordinateMap e) hM)
  apply closure_mono ?_ h
  rintro _ ⟨B,⟨C,hC,c,hc,rfl⟩,rfl⟩
  exact ⟨coordinateMap e C,⟨C,hC,rfl⟩,c,hc,coordinateMap_smul e c C⟩

theorem coordinateSource_algebraic (e : α ≃ ι) (A : Submonoid (Matrix ι ι ℂ))
    (hA : ∀M ∈ A, ∀i j, IsAlgebraic ℚ (M i j))
    {M : Matrix α α ℂ} (hM : M ∈ coordinateSource e A) :
    ∀i j, IsAlgebraic ℚ (M i j) := by
  obtain ⟨B,hB,rfl⟩ := hM
  exact fun i j => hA B hB (e i) (e j)

theorem coordinateSource_physical {G : Library} {n : ℕ} (s : Finset (Bits n))
    (u : GL s ℂ) (e : α ≃ s) {B : Matrix α α ℂ}
    (hB : B ∈ coordinateSource e (framedSectorMatrices G s u)) :
    ∃ T : Gadget G n n, Preserves s T.matrix ∧
      T.matrix * ((DualRailResource.basisEmbedding (Subtype.val : s → Bits n) * (u : Matrix s s ℂ)).submatrix id e) =
      ((DualRailResource.basisEmbedding (Subtype.val : s → Bits n) * (u : Matrix s s ℂ)).submatrix id e) * B := by
  obtain ⟨B,hB,rfl⟩ := hB
  obtain ⟨T,hT,he⟩ := framedSector_physical s u hB
  refine ⟨T,hT,?_⟩
  have hh := congrArg (fun M : Matrix (Bits n) s ℂ => M.submatrix id e) he
  rw [Matrix.submatrix_mul T.matrix _ id id e Function.bijective_id,
    Matrix.submatrix_mul _ B id e e e.bijective] at hh
  convert hh using 1 <;> rfl

theorem coordinate_complex_density {G : Library} {n : ℕ} (s : Finset (Bits n))
    [Nonempty s] [Nonempty α] (u : GL s ℂ) (e : α ≃ s)
    (hSL : (SpecialLinearGroup.toGL : SpecialLinearGroup s ℂ →* GL s ℂ).range ≤
      FramedSectorControl.conjugateGroup (sectorGroup G s) u) :
    ∀Q : SpecialLinearGroup α ℂ, Q.toPGL ∈ closure
      (ProjGenLinGroup.mk '' unitsSource (coordinateSource e (framedSectorMatrices G s u))) := by
  intro Q
  let V : SpecialLinearGroup s ℂ :=
    ⟨(Q : Matrix α α ℂ).submatrix e.symm e.symm,by rw [Matrix.det_submatrix_equiv_self]; exact Q.property⟩
  have hV := framed_group_matrix_closure s u (SpecialLinearGroup.toGL V) (hSL ⟨V,rfl⟩)
  have h := coordinate_closure e (framedSectorMatrices G s u) hV
  apply matrix_to_projective_closure
  convert h using 1
  ext i j
  change (Q : Matrix α α ℂ) i j=(Q : Matrix α α ℂ) (e.symm (e i)) (e.symm (e j))
  simp

end AmplitudeNorm.ActualSectorCompilerSource
