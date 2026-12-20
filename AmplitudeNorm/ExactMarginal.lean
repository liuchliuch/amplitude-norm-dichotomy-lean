import AmplitudeNorm.MarginalLibrary
import AmplitudeNorm.MarginalIdentity
import AmplitudeNorm.MarginalMachine
import AmplitudeNorm.LibraryFieldRetraction

/-!
# Exact marginal probabilities in the original gate field

The routed circuit over the library enlarged by adjoints has amplitude equal
to the requested marginal. The enlarged library remains tractable and has the
same gate field. A rational-linear retraction returns the result in the
original library's encoding.
-/

namespace AmplitudeNorm.Marginal
open PlanarHom.Complexity LibraryFieldRetraction

/-- On the tractable side, any subset of output wires can be prescribed. -/
theorem exactMarginalFP (G : Library) (hG : G.IsEasy) :
    ∃ p : RelationalOracle.Instance G × List ℕ → G.fixedField,
      FP (codec G) G.fieldEncoding p ∧
      ∀ i S, (p (i, S) : ℂ) = (probability i S : ℂ) := by
  let D := DaggerLibrary.library G
  let F := data D
  have hfield : F.fixedField = G.fixedField := dagger_field G
  have h := hfield.symm.le
  have he := EasyClassificationMachine.exactAmplitudeFP D (dagger_easy G hG)
  unfold TargetStatement.ExactAmplitudeFP at he
  refine ⟨_, ((fp_query G).comp he).comp (fp_retract G F h), ?_⟩
  intro i S
  let x : F.fixedField := TargetStatement.exactValue (query i S)
  have hx : (x : ℂ) ∈ G.fixedField := hfield.le x.property
  change (retract G F h x : ℂ) = _
  rw [retract_of_value G F h x ⟨x, hx⟩ rfl]
  exact query_amplitude i S

end AmplitudeNorm.Marginal
