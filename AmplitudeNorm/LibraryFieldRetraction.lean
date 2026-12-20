import AmplitudeNorm.AlgebraicFieldMerge
import AmplitudeNorm.TargetStatement

/-! A fixed rational-linear retraction returns exact amplitudes computed in an
auxiliary number field to the paper's original library output encoding. -/
noncomputable section
namespace AmplitudeNorm.LibraryFieldRetraction
open PlanarHom Complexity

def data (G : Library) : AlgebraicDataField := ⟨G.fixedField,inferInstance⟩

def inclusion (G : Library) (F : AlgebraicDataField) (h : G.fixedField ≤ F.fixedField) :
    G.fixedField →ₐ[ℚ] F.fixedField := IntermediateField.inclusion h

def retract (G : Library) (F : AlgebraicDataField) (h : G.fixedField ≤ F.fixedField) :
    F.fixedField →ₗ[ℚ] G.fixedField := (inclusion G F h).toLinearMap.leftInverse

theorem retract_inclusion (G : Library) (F : AlgebraicDataField) (h : G.fixedField ≤ F.fixedField)
    (x : G.fixedField) : retract G F h (inclusion G F h x) = x := by
  apply LinearMap.leftInverse_apply_of_inj
  exact LinearMap.ker_eq_bot.mpr (IntermediateField.inclusion_injective h)

theorem fp_retract (G : Library) (F : AlgebraicDataField) (h : G.fixedField ≤ F.fixedField) :
    FP F.fieldEncoding G.fieldEncoding (retract G F h) :=
  AlgebraicFieldMerge.fp_linearMap F (data G) (retract G F h)

theorem retract_of_value (G : Library) (F : AlgebraicDataField) (h : G.fixedField ≤ F.fixedField)
    (x : F.fixedField) (y : G.fixedField) (he : (x : ℂ) = (y : ℂ)) : retract G F h x = y := by
  have hx : x = inclusion G F h y := Subtype.ext he
  rw [hx,retract_inclusion]

/-- No efficient descent is left as an assumption: exact value agreement
and a genuine auxiliary-field evaluator suffice for the original endpoint. -/
theorem exactAmplitudeFP_of_extension (G : Library) (F : AlgebraicDataField)
    (h : G.fixedField ≤ F.fixedField) (eval : RelationalOracle.Instance G → F.fixedField)
    (hfp : FP (RelationalOracle.circuitCodec G) F.fieldEncoding eval)
    (he : ∀ i, (eval i : ℂ) = i.amplitude) : TargetStatement.ExactAmplitudeFP G := by
  apply (hfp.comp (fp_retract G F h)).congr
  intro i
  exact retract_of_value G F h (eval i) (TargetStatement.exactValue i) (he i)

end AmplitudeNorm.LibraryFieldRetraction
