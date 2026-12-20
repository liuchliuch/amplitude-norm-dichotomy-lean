import AmplitudeNorm.AlgebraicDataField

/-! A fixed finite family of auxiliary number fields has a common fixed field.
Changing coordinates is a genuine fixed rational-circuit TM2 computation. -/
noncomputable section
namespace AmplitudeNorm.AlgebraicFieldMerge
open PlanarHom Complexity ArithmeticCircuitPrimitives

theorem fp_linearMap (F E : AlgebraicDataField) (f : F.fixedField →ₗ[ℚ] E.fixedField) :
    FP F.fieldEncoding E.fieldEncoding f := by
  apply FixedFieldArithmetic.fp_of_coordinates
  intro j
  have ht (i : Fin F.fieldDimension) :=
    ((FixedFieldArithmetic.fp_coordinate F.fieldBasis i).pair
      (fp_const F.fieldEncoding BitEncoding.rat
        (E.fieldCoordinates (f (F.fieldBasis i)) j))).comp BinaryArithmetic.fp_rational_multiplication
  have hs := FiniteRationalCircuits.fp_sum F.fieldEncoding Finset.univ
    (fun x i => F.fieldCoordinates x i * E.fieldCoordinates (f (F.fieldBasis i)) j) ht
  apply hs.congr
  intro x
  have he := congrArg (fun y => E.fieldCoordinates (f y) j) (F.fieldBasis.sum_equivFun x)
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, AlgebraicDataField.fieldCoordinates] using he

theorem fp_inclusion (F E : AlgebraicDataField) (h : F.fixedField ≤ E.fixedField) :
    FP F.fieldEncoding E.fieldEncoding (IntermediateField.inclusion h) :=
  fp_linearMap F E (IntermediateField.inclusion h).toLinearMap

theorem exists_common_field {ι : Type*} [Fintype ι] (F : ι → AlgebraicDataField) :
    ∃ E : AlgebraicDataField, ∀ i, (F i).fixedField ≤ E.fixedField := by
  let z : (Σ i, Fin (F i).fieldDimension) → ℂ := fun p => ((F p.1).fieldBasis p.2 : ℂ)
  have hz : ∀ p, IsAlgebraic ℚ (z p) := fun p =>
    (F p.1).isAlgebraic_of_mem_fixedField ((F p.1).fieldBasis p.2).property
  let E := AlgebraicDataField.ofFamily z hz
  refine ⟨E, ?_⟩
  intro i a ha
  let x : (F i).fixedField := ⟨a,ha⟩
  have hsum : a = ∑ j, (F i).fieldCoordinates x j • ((F i).fieldBasis j : ℂ) := by
    have h := congrArg (fun y : (F i).fixedField => (y : ℂ)) ((F i).fieldBasis.sum_equivFun x)
    simpa only [map_sum, IntermediateField.coe_sum, IntermediateField.coe_smul, AlgebraicDataField.fieldCoordinates, x] using h.symm
  rw [hsum]
  apply E.fixedField.toSubalgebra.toSubmodule.sum_mem
  intro j hj
  apply E.fixedField.toSubalgebra.toSubmodule.smul_mem
  exact AlgebraicDataField.family_mem z hz ⟨i,j⟩

/-- Each component's exact evaluator may be transported to the one shared
field without postulating an efficient change-of-basis oracle. -/
theorem common_field_with_fp {ι : Type*} [Fintype ι] (F : ι → AlgebraicDataField) :
    ∃ E : AlgebraicDataField, ∃ embed : (i : ι) → (F i).fixedField →ₐ[ℚ] E.fixedField,
      (∀ i, FP (F i).fieldEncoding E.fieldEncoding (embed i)) ∧
      (∀ i x, ((embed i x : E.fixedField) : ℂ) = (x : ℂ)) := by
  obtain ⟨E,hE⟩ := exists_common_field F
  exact ⟨E, fun i => IntermediateField.inclusion (hE i),
    fun i => fp_inclusion (F i) E (hE i), fun _ _ => rfl⟩

end AmplitudeNorm.AlgebraicFieldMerge
