import AmplitudeNorm.CompactRecoveryProductNormalization

/-! Complete arity induction for actual compact states, conditional only on
the explicit unary Pauli-axis classification and an actual plus ray in the
same coordinates. These two frame/availability premises are NOT derived
here from no-filter, and this is not the original dichotomy theorem. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer CompactUnary CircuitTensor
variable {n : ℕ}

theorem gadget_vector_ne_zero {G : Library} (S : Gadget G 0 n) (hS : S.matrix ≠ 0) :
    (fun x => S.matrix x Fin.elim0) ≠ 0 := by
  intro h
  apply hS
  ext x y
  have hy : y = Fin.elim0 := Subsingleton.elim _ _
  rw [hy]
  exact congrFun h x

/-- The pure-marginal step derives both normalized factors from actual
computational projections and applies the unary/lower-arity hypotheses. -/
theorem actual_pure_induction_step {G : Library}
    (h1 : ∀ (T : Gadget (DaggerLibrary.library G) 0 1) (c : ℂ),
      IsNormalized (c • fun x => T.matrix x Fin.elim0) →
      IsStabilizerState (c • fun x => T.matrix x Fin.elim0))
    (ih : ∀ (T : Gadget (DaggerLibrary.library G) 0 n) (c : ℂ),
      IsNormalized (c • fun x => T.matrix x Fin.elim0) →
      IsStabilizerState (c • fun x => T.matrix x Fin.elim0))
    (S : Gadget (DaggerLibrary.library G) 0 (n+1)) (d : ℂ)
    (hn : IsNormalized (d • fun x => S.matrix x Fin.elim0))
    (hr : (marginalMatrix (fun x => S.matrix x Fin.elim0)).rank = 1) :
    IsStabilizerState (d • fun x => S.matrix x Fin.elim0) := by
  obtain ⟨U,V,c,hc,hU,hV,hfactor⟩ := actual_pure_factors S hr
  have he : (d • fun x => S.matrix x Fin.elim0) =
      (d*c) • stateTensor (fun x => V.matrix x Fin.elim0) (fun b => U.matrix b Fin.elim0) := by
    funext y
    have hy := hfactor (y ∘ left n 1) (y ∘ right n 1)
    rw [join_split] at hy
    simp only [Pi.smul_apply, smul_eq_mul, stateTensor, hy]
    ring
  have hnorm : IsNormalized ((d*c) • stateTensor (fun x => V.matrix x Fin.elim0)
      (fun b => U.matrix b Fin.elim0)) := he ▸ hn
  obtain ⟨a,b,hab,hav,hbu⟩ := normalized_product_scales
    (fun x => V.matrix x Fin.elim0) (fun b => U.matrix b Fin.elim0)
    (gadget_vector_ne_zero V hV) (d*c) hnorm
  rw [he, ← hab, ← stateTensor_smul]
  exact stabilizer_stateTensor _ _ (ih V a hav) (h1 U b hbu)

/-- Explicit unary-axis hypothesis, stated on actual rays rather than as a
surrogate easy/hard classification. -/
def UnaryPauliAxes (G : Library) : Prop :=
  ∀ (T : Gadget (DaggerLibrary.library G) 0 1) (c : ℂ),
    IsNormalized (c • fun x => T.matrix x Fin.elim0) →
    ∃ P : QMatrix 1, IsPauli P ∧ P.conjTranspose = P ∧ P ≠ 1 ∧
      P.mulVec (c • fun x => T.matrix x Fin.elim0) = (c • fun x => T.matrix x Fin.elim0)

/-- Both rank alternatives and every arity are discharged. The remaining
external obligations are precisely the common unary Pauli frame and actual
plus-ray availability, written as hypotheses rather than hidden axioms. -/
theorem all_actual_states_stabilizer {G : Library} (hG : ¬ G.HasUnaryFilter)
    (haxis : UnaryPauliAxes G)
    (R : Gadget (DaggerLibrary.library G) 0 1) (z : ℂ) (hz : z ≠ 0)
    (hR : ∀ b : Bits 1, R.matrix b Fin.elim0 = z) :
    ∀ n (S : Gadget (DaggerLibrary.library G) 0 n) (d : ℂ),
      IsNormalized (d • fun x => S.matrix x Fin.elim0) →
      IsStabilizerState (d • fun x => S.matrix x Fin.elim0) := by
  have h1 (T : Gadget (DaggerLibrary.library G) 0 1) (c : ℂ)
      (hn : IsNormalized (c • fun x => T.matrix x Fin.elim0)) :
      IsStabilizerState (c • fun x => T.matrix x Fin.elim0) :=
    (unary_stabilizer_iff _).mpr ⟨hn,haxis T c hn⟩
  intro n
  induction n with
  | zero =>
    intro S d hn
    exact zero_wire_stabilizer _ hn
  | succ n ih =>
    intro S d hn
    by_cases hr : (marginalMatrix (fun x => S.matrix x Fin.elim0)).rank = 1
    · exact actual_pure_induction_step h1 ih S d hn hr
    · exact stabilizer_rotate_iff _ |>.mp (actual_mixed_induction_step hG ih R z hz hR S d hn hr)

end AmplitudeNorm.CompactRecovery
