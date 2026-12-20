import AmplitudeNorm.CompactRecoveryCupTensor

/-! One actual maximally entangled pair supplies all Choi tests. Its
unitary twist is canceled only semantically, never by an inverse gate. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer CompactUnary GadgetTensor

/-- Actual tensor copies and boundary regrouping provide a cup at every
arity, with a unitary coefficient matrix and one nonzero global scalar. -/
theorem unitary_cup_powers {G : Library} (C : Gadget G 0 2) (W : QMatrix 1)
    (c : ℂ) (hc : c ≠ 0) (hWl : W.conjTranspose*W = 1) (hWr : W*W.conjTranspose = 1)
    (hC : (fun x => C.matrix x Fin.elim0) = c • choiVector W) :
    ∀ n, ∃ (D : Gadget G 0 (n+n)) (V : QMatrix n) (d : ℂ),
      d ≠ 0 ∧ V.conjTranspose*V = 1 ∧ V*V.conjTranspose = 1 ∧
        (fun x => D.matrix x Fin.elim0) = d • choiVector V := by
  intro n
  induction n with
  | zero =>
    refine ⟨GadgetNetwork.identity G 0, 1, 1, one_ne_zero, ?_, ?_, ?_⟩
    · simp
    · simp
    · funext x
      simp only [GadgetNetwork.identity_matrix, one_smul, choiVector, Matrix.one_apply]
      have hx : x = Fin.elim0 := by funext i; exact Fin.elim0 i
      have he : x ∘ CircuitTensor.left 0 0 = x ∘ CircuitTensor.right 0 0 := by
        funext i; exact Fin.elim0 i
      rw [if_pos hx, if_pos he]
  | succ n ih =>
    obtain ⟨D,V,d,hd,hVl,hVr,hD⟩ := ih
    obtain ⟨hl,hr⟩ := matrixTensor_unitary V W hVl hVr hWl hWr
    exact ⟨tensorChoiCups D C, matrixTensor V W, d*c, mul_ne_zero hd hc, hl, hr,
      tensorChoiCups_vector D C V W d c hD hC⟩

/-- State classification plus a single actual unitary cup forces every
actual unitary gadget to be Clifford, at arbitrary arity. -/
theorem all_unitaries_clifford_of_states_and_cup {G : Library}
    (hst : ∀ n (S : Gadget G 0 n) (d : ℂ),
      IsNormalized (d • fun x => S.matrix x Fin.elim0) →
      IsStabilizerState (d • fun x => S.matrix x Fin.elim0))
    (C : Gadget G 0 2) (W : QMatrix 1) (c : ℂ) (hc : c ≠ 0)
    (hWl : W.conjTranspose*W = 1) (hWr : W*W.conjTranspose = 1)
    (hC : (fun x => C.matrix x Fin.elim0) = c • choiVector W)
    (n : ℕ) (T : Gadget G n n) (hTl : T.matrix.conjTranspose*T.matrix = 1)
    (hTr : T.matrix*T.matrix.conjTranspose = 1) : IsClifford T.matrix := by
  obtain ⟨D,V,d,hd,hVl,hVr,hD⟩ := unitary_cup_powers C W c hc hWl hWr hC n
  exact clifford_of_actual_unitary_cup (hst (n+n)) D V d hd hVl hVr hD T hTl hTr

end AmplitudeNorm.CompactRecovery
