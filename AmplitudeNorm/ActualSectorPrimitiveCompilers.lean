import AmplitudeNorm.ActualSectorCompilerCoordinates

/-! The actual sector alphabet supplies the finite Boolean-resource compiler.
This bridge still requires physical SL control; it does not postulate control
for non-easy libraries. -/
noncomputable section
namespace AmplitudeNorm.ActualSectorCompilerSource
open scoped MatrixGroups Matrix.Norms.L2Operator
open Matrix PhysicalRestrictionClosure FramedSectorControl DualRailResource

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem sectorFrame_algebraic (D : DiagonalUnaryFrame)
    (hD : ∀b, IsAlgebraic ℚ (D.entry b)) (s : Finset (Bits 6)) :
    (∀i j, IsAlgebraic ℚ ((sectorFrameUnit D s : Matrix s s ℂ) i j)) ∧
    (∀i j, IsAlgebraic ℚ ((↑(sectorFrameUnit D s)⁻¹ : Matrix s s ℂ) i j)) := by
  have hT (x : Bits 6) : IsAlgebraic ℚ (D.tensorEntry x) :=
    CliffordAlgebraic.algebraic_prod _ _ (fun i hi => hD (x i))
  constructor
  · intro i j
    change IsAlgebraic ℚ (Matrix.diagonal (fun x : s => D.tensorEntry x.val) i j)
    simp only [Matrix.diagonal_apply]
    split_ifs
    · exact hT i
    · exact isAlgebraic_zero
  · intro i j
    change IsAlgebraic ℚ (Matrix.diagonal (fun x : s => star (D.tensorEntry x.val)) i j)
    simp only [Matrix.diagonal_apply]
    split_ifs
    · exact (hT i).algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
    · exact isAlgebraic_zero

/-- Removing one common phase makes all weight-three target coordinates fixed.
This rescaling is of the embedding, not a physical gate operation. -/
theorem normalizedEmbedding_eq (D : DiagonalUnaryFrame) (s : Finset (Bits 6)) (e : α ≃ s) :
    framedEmbedding (fun j => (e j).val) (fun j => frameValue D (e j).val) =
      (D.entry false^3 * D.entry true^3)⁻¹ •
        ((basisEmbedding (Subtype.val : s → Bits 6) *
          (sectorFrameUnit D s : Matrix s s ℂ)).submatrix id e) := by
  ext w j
  simp only [framedEmbedding,frameValue,Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply,id_eq]
  change basisEmbedding (fun j => (e j).val) w j *
    ((D.entry false^3 * D.entry true^3)⁻¹ * D.tensorEntry (e j).val) =
    (D.entry false^3 * D.entry true^3)⁻¹ *
      (basisEmbedding (Subtype.val : s → Bits 6) * Matrix.diagonal (fun x : s => D.tensorEntry x.val)) w (e j)
  rw [Matrix.mul_diagonal]
  simp only [basisEmbedding]
  split_ifs <;> ring

theorem normalized_source_physical {G : Library} (D : DiagonalUnaryFrame)
    (s : Finset (Bits 6)) (e : α ≃ s) {B : Matrix α α ℂ}
    (hB : B ∈ coordinateSource e (framedSectorMatrices G s (sectorFrameUnit D s))) :
    ∃ T : Gadget G 6 6, T.matrix *
      framedEmbedding (fun j => (e j).val) (fun j => frameValue D (e j).val) =
      framedEmbedding (fun j => (e j).val) (fun j => frameValue D (e j).val) * B := by
  obtain ⟨T,hT,he⟩ := coordinateSource_physical s (sectorFrameUnit D s) e hB
  refine ⟨T,?_⟩
  rw [normalizedEmbedding_eq,Matrix.mul_smul,Matrix.smul_mul,he]

/-- Complex SL in the actual reversible sector closure yields every required
primitive, with actual forward letters and their same algebraic scalars. -/
theorem complex_primitive_family {G : Library} {n : ℕ}
    (D : DiagonalUnaryFrame) (hD : ∀b, IsAlgebraic ℚ (D.entry b))
    (s : Finset (Bits 6)) [Nonempty s] (e : Option (Fin n) ≃ s)
    (hcover : ∀w, SelectedSectorWords.weight w=3 → w ∈ s)
    (hSL : (SpecialLinearGroup.toGL : SpecialLinearGroup s ℂ →* GL s ℂ).range ≤
      framedSectorGroup D G s)
    (β : Gadget G 2 0) (c d : ℂ) (hβ : IsOddCap β c d) (hcd : c*d ≠ 0) :
    ∀P : ResourcePrimitives.Primitive,
      LocalCompiler G (ResourcePrimitives.shape P) (ResourcePrimitives.matrix P) β
        (kappa (ResourcePrimitives.shape P) (ResourcePrimitives.matrix P) c d) := by
  let A := coordinateSource e (framedSectorMatrices G s (sectorFrameUnit D s))
  have hA : ∀B ∈ A, ∀i j, IsAlgebraic ℚ (B i j) := by
    intro B hB
    obtain ⟨hu,hi⟩ := sectorFrame_algebraic D hD s
    exact coordinateSource_algebraic e _
      (fun M hM => framedSector_algebraic s _ hu hi hM) hB
  apply complex_primitive_compilers (fun j => (e j).val)
    (Subtype.val_injective.comp e.injective) ?_
    (fun j => frameValue D (e j).val) (fun j => frameValue_norm D _)
    (fun j => frameValue_algebraic D hD _) (fun j hj => frameValue_weight_three D _ hj)
    (unitsSource A) (fun B hB => hA B.val hB)
    (coordinate_complex_density s (sectorFrameUnit D s) e hSL) ?_ β c d hβ hcd
  · intro w hw
    exact ⟨e.symm ⟨w,hcover w hw⟩,by simp⟩
  · intro B hB
    obtain ⟨T,he⟩ := normalized_source_physical D s e hB
    exact ⟨T,1,one_ne_zero,isAlgebraic_one,by simpa using he⟩

end AmplitudeNorm.ActualSectorCompilerSource
