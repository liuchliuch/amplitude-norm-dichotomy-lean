import AmplitudeNorm.CompactFlatUnary

/-! Computational observed laws of actual state gadgets. Marginalization below
is a sum of real squared amplitudes, not a physical operation. -/
noncomputable section
namespace AmplitudeNorm.CompactFlatState
open CircuitTensor CompactUnary LiveWireNetwork CompactFlatProbability CompactFlatUnary
open scoped BigOperators

/-- A wire layout with explicitly separated observed and unobserved outputs. -/
def layout (n m : ℕ) : Fin (n+m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm

/-- Boundary equivalences can change the order and arity presentation of ports. -/
def stateRewire {G : Library} {N M : ℕ} (S : Gadget G 0 N) (e : Fin N ≃ Fin M) :
    Gadget G 0 M := rewire S (Equiv.refl _) e

@[simp] theorem stateRewire_matrix {G : Library} {N M : ℕ}
    (S : Gadget G 0 N) (e : Fin N ≃ Fin M) (y : Bits M) :
    (stateRewire S e).matrix y Fin.elim0 = S.matrix (y ∘ e) Fin.elim0 := by
  simp [stateRewire,rewire_matrix]

/-- Observed probabilities; hidden outputs are summed only mathematically. -/
def observed {n m : ℕ} (s : Bits (n+m) → ℂ) : Bits n → ℝ :=
  fun x => ∑ z : Bits m, Complex.normSq (s (join x z))

 theorem observed_nonneg {n m : ℕ} (s : Bits (n+m) → ℂ) (x : Bits n) :
    0 ≤ observed s x := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _


/-- Move the leading output to the final position, preserving all other bits. -/
def firstToLast (n m : ℕ) : Fin ((n+1)+m) ≃ Fin (n+(m+1)) :=
  (finCongr (Nat.add_right_comm n 1 m)).trans (finRotate ((n+m)+1)).symm

 theorem firstToLast_join {n m : ℕ} (x : Bits n) (z : Bits m) (b : Bool) :
    join x (Fin.snoc z b) ∘ firstToLast n m = join (Fin.cons b x) z := by
  rw [join,Fin.append_snoc,Fin.snoc_eq_cons_rotate]
  rw [join,Fin.append_cons]
  funext i
  simp [firstToLast,Function.comp_def,finCongr_apply]

/-- Pinning the first observed bit is an ordinary actual boundary pin. -/
def condition {G : Library} {n m : ℕ} (S : Gadget G 0 ((n+1)+m)) (b : Bool) :
    Gadget G 0 (n+m) :=
  pinFirst (stateRewire S (finCongr (Nat.add_right_comm n 1 m))) b

 theorem condition_matrix {G : Library} {n m : ℕ}
    (S : Gadget G 0 ((n+1)+m)) (b : Bool) (x : Bits n) (z : Bits m) :
    (condition S b).matrix (join x z) Fin.elim0 =
      S.matrix (join (Fin.cons b x) z) Fin.elim0 := by
  simp only [condition,pinFirst_matrix,stateRewire_matrix]
  congr 1
  exact (Fin.append_cons b x z).symm

/-- The hidden-bit marginal is represented by the same state with renamed
outputs. No coherent addition of amplitudes or discarded physical wire occurs. -/
def hideFirst {G : Library} {n m : ℕ} (S : Gadget G 0 ((n+1)+m)) :
    Gadget G 0 (n+(m+1)) := stateRewire S (firstToLast n m)

 theorem hideFirst_matrix {G : Library} {n m : ℕ}
    (S : Gadget G 0 ((n+1)+m)) (x : Bits n) (z : Bits m) (b : Bool) :
    (hideFirst (n := n) (m := m) S).matrix (join x (Fin.snoc z b)) Fin.elim0 =
      S.matrix (join (Fin.cons b x) z) Fin.elim0 := by
  simp only [hideFirst,stateRewire_matrix,firstToLast_join]

 theorem sum_bits_snoc {A : Type*} [AddCommMonoid A] {n : ℕ}
    (f : Bits (n+1) → A) :
    ∑ x,f x = (∑ x,f (Fin.snoc x false)) + ∑ x,f (Fin.snoc x true) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).sum_comp]
  simp only [Fintype.sum_prod_type,Fin.snocEquiv,Equiv.coe_fn_mk,Fintype.sum_bool]
  exact add_comm _ _

 theorem observed_condition {G : Library} {n m : ℕ}
    (S : Gadget G 0 ((n+1)+m)) (b : Bool) :
    observed (fun y => (condition S b).matrix y Fin.elim0) =
      slice (observed (fun y => S.matrix y Fin.elim0)) b := by
  funext x
  simp [observed,slice,condition_matrix]

 theorem observed_hideFirst {G : Library} {n m : ℕ}
    (S : Gadget G 0 ((n+1)+m)) :
    observed (fun y => (hideFirst (n := n) (m := m) S).matrix y Fin.elim0) =
      fun x => slice (observed (fun y => S.matrix y Fin.elim0)) false x +
        slice (observed (fun y => S.matrix y Fin.elim0)) true x := by
  funext x
  simp only [observed,sum_bits_snoc,hideFirst_matrix,slice]

 theorem observed_slice_mass {G : Library} {n m : ℕ}
    (S : Gadget G 0 ((n+1)+m)) (b : Bool) :
    (∑ x, slice (observed (fun y => S.matrix y Fin.elim0)) b x) =
      lastMass (fun y => (hideFirst (n := n) (m := m) S).matrix y Fin.elim0) b := by
  change _ = ∑ z : Bits (n+m), Complex.normSq ((hideFirst (n := n) (m := m) S).matrix
    (join (n := n+m) (m := 1) z (fun _ => b)) Fin.elim0)
  rw [← (joinEquiv n m).sum_comp (fun z : Bits (n+m) =>
    Complex.normSq ((hideFirst (n := n) (m := m) S).matrix (join (n := n+m) (m := 1) z (fun _ => b)) Fin.elim0)),
    Fintype.sum_prod_type]
  simp only [joinEquiv,Equiv.coe_fn_mk]
  simp only [join,Fin.append_right_eq_snoc]
  simp only [← Fin.append_snoc,slice,observed]
  simp only [show ∀ (x : Bits n) (z : Bits m),
    (hideFirst (n := n) (m := m) S).matrix (Fin.append x (Fin.snoc z b)) Fin.elim0 =
      S.matrix (join (Fin.cons b x) z) Fin.elim0 from fun x z => hideFirst_matrix S x z b]

/-- Every observed law of an actual state, including all hidden-bit marginals
and all computational conditions, satisfies the full recursive balance law. -/
theorem observed_balanced {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) {n m : ℕ} (S : Gadget (DaggerLibrary.library G) 0 (n+m)) :
    Balanced (observed (fun y => S.matrix y Fin.elim0)) := by
  induction n generalizing m with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_,?_,?_,?_⟩
    · rw [← observed_condition S false]
      exact ih (condition S false)
    · rw [← observed_condition S true]
      exact ih (condition S true)
    · rw [← observed_hideFirst S]
      exact ih (hideFirst (n := n) (m := m) S)
    · simpa only [observed_slice_mass] using
        state_last_balanced hcoh hf (hideFirst (n := n) (m := m) S)

/-- All nonzero squared amplitudes of an actual state are equal. This is
proved from the original no-coherence and no-filter assumptions alone. -/
theorem state_flat {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) {n : ℕ} (S : Gadget (DaggerLibrary.library G) 0 n) :
    Flat (fun y => Complex.normSq (S.matrix y Fin.elim0)) := by
  have hb := observed_balanced hcoh hf (m := 0) S
  have hh : observed (m := 0) (fun y => S.matrix y Fin.elim0) =
      fun y => Complex.normSq (S.matrix y Fin.elim0) := by
    funext y
    simp [observed,join,Fin.append_right_nil]
  rw [hh] at hb
  exact balanced_flat _ (fun _ => Complex.normSq_nonneg _) hb

end AmplitudeNorm.CompactFlatState
