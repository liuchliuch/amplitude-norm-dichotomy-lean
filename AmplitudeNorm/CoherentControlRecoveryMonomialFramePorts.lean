import AmplitudeNorm.CoherentControlRecoveryMonomialFrameFlatGeneric
import AmplitudeNorm.CoherentControlRecoveryOrderedPositions

/-! Arbitrary retained ports are physical ordered-port reindexings. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open MvPolynomial CompactUnary CompactAxis CompactMixedResume CircuitTensor
open CoherentMeasurementRecovery CoherentReversiblePencilRecovery

theorem boundaryPolynomial_relabel {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : β ≃ α) (A : (α → Bool) → ℂ) :
    rename (fun p : α × Bool => (e.symm p.1,p.2)) (boundaryPolynomial A) =
      boundaryPolynomial (fun z : β → Bool => A (z ∘ e.symm)) := by
  classical
  simp only [boundaryPolynomial, map_sum, map_mul, map_prod, rename_C, rename_X]
  rw [← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl Bool))]
  apply Finset.sum_congr rfl
  intro z hz
  change C (A (z ∘ e.symm)) * _ = C (A (z ∘ e.symm)) * _
  congr 1
  rw [← e.prod_comp]
  simp

def mixedToFlat {n : ℕ} (I O : Equiv.Perm (Fin (n+1))) :
    (OtherMixedPorts (O (right n 1 0)) (I (right n 1 0)) × Bool) ≃
      ((Fin n ⊕ Fin n) × Bool) :=
  Equiv.prodCongr (otherMixedEquiv I O).symm (Equiv.refl Bool)

theorem mixedPolynomial_relabel {n : ℕ} (U : QMatrix (n+1))
    (I O : Equiv.Perm (Fin (n+1))) :
    (boundaryMatrixPolynomial (mixedCoefficients U (O (right n 1 0)) (I (right n 1 0)))).map
      (rename (mixedToFlat I O)) =
      flatMixedPolynomial (U.submatrix (fun y => y ∘ O.symm) (fun x => x ∘ I.symm)) := by
  funext a b
  change rename (fun p => ((otherMixedEquiv I O).symm p.1,p.2))
    (boundaryPolynomial _) = _
  rw [boundaryPolynomial_relabel]
  congr 1
  funext z
  exact mixedCoefficients_order U I O a b z

theorem ordered_generic_physical_entry_test {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    {n : ℕ} (U : QMatrix (n+1)) (hU : U.conjTranspose*U=1)
    (hphysical : U ∈ CoherentControl.rectangularClosure G (n+1) (n+1))
    (I O : Equiv.Perm (Fin (n+1)))
    (P : MvPolynomial (OtherMixedPorts (O (right n 1 0)) (I (right n 1 0)) × Bool) ℂ)
    (hp : ∀ a ∈ P.support, ∀ i, a (i,false)+a (i,true)=2) (hP : P ≠ 0)
    (hD : (boundaryMatrixPolynomial
      (mixedCoefficients U (O (right n 1 0)) (I (right n 1 0)))).det ≠ 0) :
    ∃ x, eval x P ≠ 0 ∧ ∃ u : CoherentUnaryLieResume.UnaryMatrixˣ,
      u ∈ CoherentUnaryLieRecovery.physicalUnaryGroup G ∧
      (boundaryMatrixPolynomial (mixedCoefficients U (O (right n 1 0)) (I (right n 1 0)))).map
        (eval x) = (u : CoherentUnaryLieResume.UnaryMatrix) := by
  let f := mixedToFlat I O
  let W := U.submatrix (fun y => y ∘ O.symm) (fun x => x ∘ I.symm)
  have hW : W.conjTranspose * W = 1 := by
    change U.conjTranspose.submatrix (wireBits I.symm) (wireBits O.symm) *
      U.submatrix (wireBits O.symm) (wireBits I.symm) = 1
    rw [Matrix.submatrix_mul_equiv, hU]
    simp
  have hWa : W ∈ CoherentControl.rectangularClosure G (n+1) (n+1) :=
    orderedReindex_available O.symm I.symm U hphysical
  have hrename : rename f P ≠ 0 := fun he => hP ((rename_injective f f.injective) (by simpa using he))
  have hdegree : ∀ a ∈ (rename f P).support, ∀ i, a (i,false)+a (i,true)=2 := by
    intro a ha i
    have h := rename_pair_degree f f.injective P
      (otherMixedEquiv I O i,false) (otherMixedEquiv I O i,true) 2
      (fun a ha => hp a ha (otherMixedEquiv I O i)) a ha
    simpa [f,mixedToFlat] using h
  have hm := mixedPolynomial_relabel U I O
  have hdet : (flatMixedPolynomial W).det ≠ 0 := by
    rw [← hm]
    have he := (rename f).toRingHom.map_det
      (boundaryMatrixPolynomial (mixedCoefficients U (O (right n 1 0)) (I (right n 1 0))))
    intro hz
    apply hD
    apply rename_injective f f.injective
    simpa using he.trans hz
  obtain ⟨x,hx,u,hu,he⟩ := flat_generic_physical_entry_test hfilter hcoh n W hW hWa
    (rename f P) hdegree hrename hdet
  refine ⟨x ∘ f, ?_,u,hu,?_⟩
  · simpa only [eval_rename] using hx
  · rw [← hm] at he
    have hc : (boundaryMatrixPolynomial
        (mixedCoefficients U (O (right n 1 0)) (I (right n 1 0)))).map (eval (x ∘ f)) =
        ((boundaryMatrixPolynomial
        (mixedCoefficients U (O (right n 1 0)) (I (right n 1 0)))).map (rename f)).map (eval x) := by
      funext a b
      exact (eval_rename f x _).symm
    exact hc.trans he

theorem native_generic_physical_entry_test {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    {n : ℕ} (U : QMatrix n) (hU : U.conjTranspose*U=1)
    (hphysical : U ∈ CoherentControl.rectangularClosure G n n) (i j : Fin n)
    (P : MvPolynomial (OtherMixedPorts i j × Bool) ℂ)
    (hp : ∀ a ∈ P.support, ∀ p, a (p,false)+a (p,true)=2) (hP : P ≠ 0)
    (hD : (boundaryMatrixPolynomial (mixedCoefficients U i j)).det ≠ 0) :
    ∃ x, eval x P ≠ 0 ∧ ∃ u : CoherentUnaryLieResume.UnaryMatrixˣ,
      u ∈ CoherentUnaryLieRecovery.physicalUnaryGroup G ∧
      (boundaryMatrixPolynomial (mixedCoefficients U i j)).map (eval x) =
        (u : CoherentUnaryLieResume.UnaryMatrix) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let I := Equiv.swap (right n 1 0) j
    let O := Equiv.swap (right n 1 0) i
    have hI : I (right n 1 0) = j := Equiv.swap_apply_left _ _
    have hO : O (right n 1 0) = i := Equiv.swap_apply_left _ _
    have h := ordered_generic_physical_entry_test hfilter hcoh U hU hphysical I O
    rw [hI,hO] at h
    exact h P hp hP hD

/-- Original hypotheses, with an available entangling unitary, exclude EVERY
orthonormal monomial frame of the actual reversible unary group. No generic
contraction, input selection, rank certificate, or physical-frame assumption
remains. -/
theorem actual_entangler_no_monomial_frame {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    {n : ℕ} (U : QMatrix n) (hent : ¬ IsProductPreserving U)
    (hl : U.conjTranspose*U=1) (hr : U*U.conjTranspose=1)
    (hphysical : U ∈ CoherentControl.rectangularClosure G n n)
    (V : Matrix Bool Bool ℂ) (hVl : V.conjTranspose*V=1) (hVr : V*V.conjTranspose=1) :
    ¬ (∀ u : CoherentUnaryLieResume.UnaryMatrixˣ,
      u ∈ CoherentUnaryLieRecovery.physicalUnaryGroup G →
      Diagonal (V.conjTranspose.submatrix finTwoEquiv finTwoEquiv *
        (u : CoherentUnaryLieResume.UnaryMatrix) * V.submatrix finTwoEquiv finTwoEquiv) ∨
      Antidiagonal (V.conjTranspose.submatrix finTwoEquiv finTwoEquiv *
        (u : CoherentUnaryLieResume.UnaryMatrix) * V.submatrix finTwoEquiv finTwoEquiv)) := by
  apply no_monomial_frame_of_native_generic_tests U hent hl hr V hVl hVr
  intro i j hd P hp hn
  exact native_generic_physical_entry_test hfilter hcoh U hl hphysical i j P hp hn hd

theorem native_entangler_no_monomial_frame {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (g : Fin G.gateCount) (hg : ¬ IsProductPreserving (G.matrix g))
    (V : Matrix Bool Bool ℂ) (hVl : V.conjTranspose*V=1) (hVr : V*V.conjTranspose=1) :
    ¬ (∀ u : CoherentUnaryLieResume.UnaryMatrixˣ,
      u ∈ CoherentUnaryLieRecovery.physicalUnaryGroup G →
      Diagonal (V.conjTranspose.submatrix finTwoEquiv finTwoEquiv *
        (u : CoherentUnaryLieResume.UnaryMatrix) * V.submatrix finTwoEquiv finTwoEquiv) ∨
      Antidiagonal (V.conjTranspose.submatrix finTwoEquiv finTwoEquiv *
        (u : CoherentUnaryLieResume.UnaryMatrix) * V.submatrix finTwoEquiv finTwoEquiv)) := by
  apply actual_entangler_no_monomial_frame hfilter hcoh (G.matrix g) hg
    (G.left_unitary g) (G.right_unitary g) _ V hVl hVr
  simpa only [nativeGadget_matrix] using CoherentControl.rectangular_actual_mem (nativeGadget G g)

end AmplitudeNorm.CoherentControlRecovery
