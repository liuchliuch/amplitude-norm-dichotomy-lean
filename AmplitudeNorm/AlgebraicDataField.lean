import AmplitudeNorm.FixedFieldCoordinates

/-! # A fixed number field for auxiliary algebraic data

Normalizer scalars, fixed target states and original gate entries can be placed
in one finite extension. This mathematical numerical field is not a new physical
gate library. No uniform algorithm constructing the field is asserted.
-/
noncomputable section
namespace AmplitudeNorm

structure AlgebraicDataField where
  fixedField : IntermediateField ℚ ℂ
  finiteDimensional : FiniteDimensional ℚ fixedField

attribute [instance] AlgebraicDataField.finiteDimensional

namespace AlgebraicDataField

/-- A fixed finite algebraic family generates a genuine number field. -/
def ofFamily {ι : Type*} [Finite ι] (z : ι → ℂ) (hz : ∀ i, IsAlgebraic ℚ (z i)) :
    AlgebraicDataField where
  fixedField := IntermediateField.adjoin ℚ (Set.range z)
  finiteDimensional := by
    let : Finite (Set.range z) := (Set.finite_range z).to_subtype
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨i,rfl⟩
    exact (hz i).isIntegral

 theorem family_mem {ι : Type*} [Finite ι] (z : ι → ℂ) (hz : ∀ i, IsAlgebraic ℚ (z i))
    (i : ι) : z i ∈ (ofFamily z hz).fixedField :=
  IntermediateField.subset_adjoin ℚ (Set.range z) ⟨i,rfl⟩

/-- All original gate entries plus any finite extra algebraic constants. -/
def forLibrary (G : Library) {ι : Type*} [Finite ι]
    (z : ι → ℂ) (hz : ∀ i, IsAlgebraic ℚ (z i)) : AlgebraicDataField :=
  ofFamily (Sum.elim (fun i : G.EntryIndex => G.matrix i.1 i.2.1 i.2.2) z)
    (by intro i; cases i with
        | inl i => exact G.algebraic _ _ _
        | inr i => exact hz i)

 theorem libraryField_le (G : Library) {ι : Type*} [Finite ι]
    (z : ι → ℂ) (hz : ∀ i, IsAlgebraic ℚ (z i)) :
    G.fixedField ≤ (forLibrary G z hz).fixedField := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  exact family_mem _ _ (Sum.inl i)

 theorem extra_mem (G : Library) {ι : Type*} [Finite ι]
    (z : ι → ℂ) (hz : ∀ i, IsAlgebraic ℚ (z i)) (i : ι) :
    z i ∈ (forLibrary G z hz).fixedField := family_mem _ _ (Sum.inr i)

abbrev fieldDimension (F : AlgebraicDataField) := Module.finrank ℚ F.fixedField

def fieldBasis (F : AlgebraicDataField) :
    Module.Basis (Fin F.fieldDimension) ℚ F.fixedField := Module.finBasis ℚ F.fixedField

def fieldCoordinates (F : AlgebraicDataField) :
    F.fixedField ≃ₗ[ℚ] (Fin F.fieldDimension → ℚ) := F.fieldBasis.equivFun

def fieldEncoding (F : AlgebraicDataField) : PlanarHom.Complexity.BitEncoding F.fixedField :=
  PlanarHom.Complexity.numberFieldEncoding F.fieldBasis

 theorem isAlgebraic_of_mem_fixedField (F : AlgebraicDataField) {z : ℂ}
    (hz : z ∈ F.fixedField) : IsAlgebraic ℚ z :=
  IntermediateField.isAlgebraic_iff.mp
    (IsAlgebraic.of_finite ℚ (⟨z,hz⟩ : F.fixedField))

open PlanarHom Complexity ArithmeticCircuitPrimitives
 theorem fp_field_addition (F : AlgebraicDataField) :
    FP (F.fieldEncoding.prod F.fieldEncoding) F.fieldEncoding
      (fun p : F.fixedField × F.fixedField => p.1 + p.2) :=
  FixedFieldArithmetic.fp_addition F.fieldBasis

 theorem fp_field_multiplication (F : AlgebraicDataField) :
    FP (F.fieldEncoding.prod F.fieldEncoding) F.fieldEncoding
      (fun p : F.fixedField × F.fixedField => p.1 * p.2) :=
  FixedFieldArithmetic.fp_multiplication F.fieldBasis

 theorem fp_field_inverse (F : AlgebraicDataField) :
    FP F.fieldEncoding F.fieldEncoding (fun x : F.fixedField => x⁻¹) :=
  FixedFieldArithmetic.fp_inverse F.fieldBasis

 theorem fp_field_division (F : AlgebraicDataField) :
    FP (F.fieldEncoding.prod F.fieldEncoding) F.fieldEncoding
      (fun p : F.fixedField × F.fixedField => p.1 / p.2) :=
  FixedFieldArithmetic.fp_division F.fieldBasis

 theorem fp_field_equality (F : AlgebraicDataField) [DecidableEq F.fixedField] :
    FP (F.fieldEncoding.prod F.fieldEncoding) BitEncoding.bool
      (fun p : F.fixedField × F.fixedField => decide (p.1 = p.2)) :=
  FixedFieldArithmetic.fp_equality F.fieldBasis

end AlgebraicDataField
end AmplitudeNorm
