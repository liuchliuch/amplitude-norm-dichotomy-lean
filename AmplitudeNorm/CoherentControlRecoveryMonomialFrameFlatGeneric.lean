import AmplitudeNorm.CoherentControlRecoveryMonomialFrameResidual

/-! Generic degree-two tests on an original unitary contraction are compiled
into actual reversible unary group members under filter and coherence. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open MvPolynomial CoherentMeasurementRecovery CoherentControl

 theorem flat_generic_physical_entry_test {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (n : ℕ) (U : QMatrix (n+1)) (hU : U.conjTranspose*U=1)
    (hphysical : U ∈ rectangularClosure G (n+1) (n+1))
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Bool) ℂ)
    (hp : ∀ a ∈ P.support, ∀ i, a (i,false)+a (i,true)=2)
    (hP : P ≠ 0) (hD : (flatMixedPolynomial U).det ≠ 0) :
    ∃ x : ((Fin n ⊕ Fin n) × Bool) → ℂ, eval x P ≠ 0 ∧
      ∃ u : CoherentUnaryLieResume.UnaryMatrixˣ,
        u ∈ CoherentUnaryLieRecovery.physicalUnaryGroup G ∧
        (flatMixedPolynomial U).map (eval x) = (u : CoherentUnaryLieResume.UnaryMatrix) := by
  obtain ⟨v,hv,hvn,hva,hPv,hDv⟩ := select_all_input_pairs hfilter hcoh n P
    (flatMixedPolynomial U).det (fun a ha i => hp a ha (.inr i))
    (fun a ha i => flatMixedPolynomial_det_degree U a ha (.inr i)) hP hD
  have hP' := fixedInputResidual_ne_zero n P v hPv
  obtain ⟨hdegree,hfree⟩ := fixedInputResidual_degrees n P hp v
  have hD' := fixedInputResidual_ne_zero n (flatMixedPolynomial U).det v hDv
  rw [flatMixedPolynomial_det_residual] at hD'
  obtain ⟨E,s,hs,hE,hw,u,hu,he⟩ := fixed_inputs_generic_inverse hfilter hcoh n U hU hphysical
    v hvn hva (fixedInputResidual n P v) (fun _ => 2) hdegree hfree hP' hD'
  rw [eval_fixedInputResidual] at hw
  refine ⟨_,hw,u,hu,?_⟩
  exact (flatMixedPolynomial_eval U v E).trans he.symm

end AmplitudeNorm.CoherentControlRecovery
