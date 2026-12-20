import AmplitudeNorm.PhysicalRestrictionClosure

namespace AmplitudeNorm.ExactSectorPreservation
open CircuitUnitarity

noncomputable def oneOutputState {G : Library} {m n : ℕ} (T : Gadget G m n)
    (x : Bits m) (base : Bits n) (p : Fin 1 ↪ Fin n) : Gadget G 0 1 where
  width := T.width
  circuit := T.circuit
  inputPorts := emptyPorts T.width
  outputPorts := p.trans T.outputPorts
  initialBits := fillPorts T.inputPorts T.initialBits x
  finalBits := fillPorts T.outputPorts T.finalBits base

theorem oneOutputState_matrix {G : Library} {m n : ℕ} (T : Gadget G m n)
    (x : Bits m) (base : Bits n) (p : Fin 1 ↪ Fin n) (z : Bits 1) :
    (oneOutputState T x base p).matrix z Fin.elim0 = T.matrix (fillPorts p base z) x := by
  unfold oneOutputState Gadget.matrix
  rw [fill_empty,GadgetComposition.fill_nested]

/-- Two supported outputs in one physical column cannot differ at exactly one bit. -/
theorem not_single_bit_support {G : Library} (hG : ¬ G.HasForwardCoherence)
    {m n : ℕ} (T : Gadget G m n) (x : Bits m) (y z : Bits n) (j : Fin n)
    (hj : y j ≠ z j) (ho : ∀ k, k ≠ j → y k = z k)
    (hy : T.matrix y x ≠ 0) (hz : T.matrix z x ≠ 0) : False := by
  let p : Fin 1 ↪ Fin n := ⟨fun _ => j,fun _ _ _ => Subsingleton.elim _ _⟩
  let S := oneOutputState T x z p
  have he : SameOutside p y z := by
    intro k hk
    exact ho k (fun h => hk ⟨0,h.symm⟩)
  have hsy : S.matrix (fun _ => y j) Fin.elim0 ≠ 0 := by
    change (oneOutputState T x z p).matrix (y ∘ p) Fin.elim0 ≠ 0
    rw [oneOutputState_matrix,fill_recover p z y he]
    exact hy
  have hsz : S.matrix (fun _ => z j) Fin.elim0 ≠ 0 := by
    change (oneOutputState T x z p).matrix (z ∘ p) Fin.elim0 ≠ 0
    rw [oneOutputState_matrix,fill_recover p z z (fun _ _ => rfl)]
    exact hz
  apply hG
  refine ⟨S,?_⟩
  cases hyy : y j <;> cases hzz : z j <;> simp_all

/-- Nonzero diagonal entries force every Hamming-distance-one entry to vanish. -/
theorem single_flip_zero {G : Library} (hG : ¬ G.HasForwardCoherence)
    {n : ℕ} (T : Gadget G n n) (x y : Bits n) (j : Fin n)
    (hj : y j ≠ x j) (ho : ∀ k, k ≠ j → y k = x k)
    (hx : T.matrix x x ≠ 0) : T.matrix y x = 0 := by
  by_contra hy
  exact not_single_bit_support hG T x y x j hj ho hy hx

def parity2 (x : Bits 2) : Bool := xor (x 0) (x 1)

/-- An actual two-wire gadget with nonzero diagonal preserves parity exactly. -/
theorem parity_entry_zero {G : Library} (hG : ¬ G.HasForwardCoherence)
    (T : Gadget G 2 2) (hdiag : ∀ x, T.matrix x x ≠ 0)
    (x y : Bits 2) (hp : parity2 y ≠ parity2 x) : T.matrix y x = 0 := by
  have hex : ∃ j : Fin 2, y j ≠ x j ∧ ∀ k, k ≠ j → y k = x k := by
    by_cases h0 : y 0 = x 0
    · refine ⟨1,?_,?_⟩
      · intro h1; exact hp (by simp [parity2,h0,h1])
      · intro k hk; fin_cases k; exact h0; exact (hk rfl).elim
    · refine ⟨0,h0,?_⟩
      intro k hk
      fin_cases k
      · exact (hk rfl).elim
      · cases a : y 0 <;> cases b : y 1 <;> cases c : x 0 <;> cases d : x 1 <;>
          simp_all [parity2]
  obtain ⟨j,hj,ho⟩ := hex
  exact single_flip_zero hG T x y j hj ho (hdiag x)

/-- The open diagonal-nonvanishing neighborhood avoids a norm-dependent radius. -/
def diagonalNeighborhood : Set (QMatrix 2) := {M | ∀ x, M x x ≠ 0}

theorem diagonalNeighborhood_open : IsOpen diagonalNeighborhood := by
  unfold diagonalNeighborhood
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun x => isOpen_ne.preimage (by fun_prop : Continuous (fun M : QMatrix 2 => M x x))

theorem one_mem_diagonalNeighborhood : (1 : QMatrix 2) ∈ diagonalNeighborhood := by
  intro x
  simp

/-- Arbitrary scalar representatives near identity preserve the same exact zeros. -/
theorem parity_of_representative {G : Library} (hG : ¬ G.HasForwardCoherence)
    (T : Gadget G 2 2) (c : ℂ) (hc : c • T.matrix ∈ diagonalNeighborhood)
    (x y : Bits 2) (hp : parity2 y ≠ parity2 x) : T.matrix y x = 0 := by
  apply parity_entry_zero hG T ?_ x y hp
  intro z hz
  have hn := hc z
  simp [hz] at hn

end AmplitudeNorm.ExactSectorPreservation
