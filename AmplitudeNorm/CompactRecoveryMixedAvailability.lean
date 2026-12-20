import AmplitudeNorm.CompactResumeMixedGadget

/-! Every symbolic mixed contraction with literal state/effect boundary
weights is an actual unary gadget, for arbitrary retained ports. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactUnary CompactAxis CompactBoundary CircuitTensor CompactMixedResume

def actualMixedWeight {G : Library} {n : ℕ} {i j : Fin n}
    (R : OtherMixedPorts i j → Gadget (DaggerLibrary.library G) 0 1)
    (p : OtherMixedPorts i j) : ℂ × ℂ :=
  match p.val with
  | .inl _ => (star (rayCoordinates (R p)).1, star (rayCoordinates (R p)).2)
  | .inr _ => rayCoordinates (R p)

theorem exists_actual_mixedContract {G : Library} {n : ℕ}
    (T : Gadget (DaggerLibrary.library G) n n) (i j : Fin n)
    (R : OtherMixedPorts i j → Gadget (DaggerLibrary.library G) 0 1) :
    ∃ S : Gadget (DaggerLibrary.library G) 1 1,
      finUnary S.matrix = mixedContract T.matrix i j (actualMixedWeight R) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let I : Fin (n+1) ≃ Fin (n+1) := Equiv.swap (right n 1 0) j
    let O : Fin (n+1) ≃ Fin (n+1) := Equiv.swap (right n 1 0) i
    have hI : I (right n 1 0) = j := Equiv.swap_apply_left _ _
    have hO : O (right n 1 0) = i := Equiv.swap_apply_left _ _
    suffices hh : ∀ (R' : OtherMixedPorts (O (right n 1 0)) (I (right n 1 0)) →
        Gadget (DaggerLibrary.library G) 0 1),
        ∃ S : Gadget (DaggerLibrary.library G) 1 1,
        finUnary S.matrix = mixedContract T.matrix (O (right n 1 0)) (I (right n 1 0))
          (actualMixedWeight R') by
      rw [hI,hO] at hh
      exact hh R
    intro R'
    let e := otherMixedEquiv I O
    let P := fun k : Fin n => R' (e (.inr k))
    let Q := fun k : Fin n => R' (e (.inl k))
    refine ⟨unaryContract T P Q I O, ?_⟩
    rw [unaryContract_eq_mixedContract]
    congr 1
    funext p
    obtain ⟨q,rfl⟩ := e.surjective p
    change (boundaryWeights P Q (e.symm (e q)) false,
      boundaryWeights P Q (e.symm (e q)) true) = _
    rw [e.symm_apply_apply]
    cases q with
    | inl k => rfl
    | inr k => rfl

end AmplitudeNorm.CompactRecovery
