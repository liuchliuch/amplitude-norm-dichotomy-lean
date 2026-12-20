import AmplitudeNorm.ProductMachineTransition
import AmplitudeNorm.ProductMachineFieldSemantics

/-! Exact correspondence of the binary-list implementation and ordered physical
placements. Every input port is read from the original vector snapshot. -/
noncomputable section
namespace AmplitudeNorm.ProductMachinePlacement
open ProductMachineTransition MonomialMachineLists

@[simp] theorem writeVec_ofFn (G : Library) {n : ℕ}
    (f : Fin n → Vec G) (i : Fin n) (v : Vec G) :
    writeVec G (List.ofFn f) i.val v = List.ofFn (Function.update f i v) := by
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    simp only [writeVec, List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, Nat.zero_add]
    by_cases hi : k = i.val
    · subst k
      simp
    · have hn : (⟨k, by simpa using hk'⟩ : Fin n) ≠ i := by
        intro hh
        exact hi (congrArg Fin.val hh)
      simp [hi, Function.update_of_ne hn]

/-- An abstract finite patch fold used only to verify the implemented list fold. -/
def updateFunctions {G : Library} {α β : Type*} [DecidableEq β] (t : α → β) (v : α → Vec G)
    : List α → (β → Vec G) → (β → Vec G)
  | [], f => f
  | i :: is, f => updateFunctions t v is (Function.update f (t i) (v i))

theorem updateFunctions_off {G : Library} {α β : Type*} [DecidableEq β]
    (t : α → β) (v : α → Vec G) (is : List α) (f : β → Vec G) (k : β)
    (hk : ∀ i ∈ is, k ≠ t i) : updateFunctions t v is f k = f k := by
  induction is generalizing f with
  | nil => rfl
  | cons i is ih =>
    rw [updateFunctions, ih _ (fun j hj => hk j (by simp [hj]))]
    exact Function.update_of_ne (hk i (by simp)) _ _

theorem updateFunctions_on {G : Library} {α β : Type*} [DecidableEq β]
    (t : α → β) (ht : Function.Injective t) (v : α → Vec G)
    (is : List α) (f : β → Vec G) (i : α) (hi : i ∈ is) :
    updateFunctions t v is f (t i) = v i := by
  classical
  induction is generalizing f with
  | nil => simp at hi
  | cons j js ih =>
    rw [updateFunctions]
    by_cases him : i ∈ js
    · exact ih _ him
    · have hij : i = j := (List.mem_cons.mp hi).resolve_right him
      subst j
      rw [updateFunctions_off]
      · simp
      · intro j hj he
        exact him ((ht he) ▸ hj)

theorem updatePorts_ofFn {G : Library} {m n : ℕ} (w : Fin m ↪ Fin n)
    (p : Equiv.Perm (Fin m)) (A : Fin m → Matrix Bool Bool G.fixedField)
    (old f : Fin n → Vec G) (is : List (Fin m)) :
    updatePorts G p A is (List.ofFn old, List.ofFn (fun j => (w j).val)) (List.ofFn f) =
      List.ofFn (updateFunctions (fun i => w (p i)) (fun i => unary G (A i) (old (w i))) is f) := by
  induction is generalizing f with
  | nil => rfl
  | cons i is ih =>
    simp only [updatePorts, portUpdate, lookup_ofFn, writeVec_ofFn]
    exact ih _

abbrev encodeVectors {G : Library} {n : ℕ}
    (f : Fin n → Bool → G.fixedField) : List (Vec G) :=
  List.ofFn (fun i => (f i false, f i true))

abbrev encodeState {G : Library} {n : ℕ}
    (s : ProductMachineFieldSemantics.State G n) : State G := (s.1, encodeVectors s.2)

@[simp] theorem unary_pair {G : Library} (A : Matrix Bool Bool G.fixedField)
    (f : Bool → G.fixedField) :
    unary G A (f false, f true) =
      ((∑ a : Bool, A false a * f a), (∑ a : Bool, A true a * f a)) := by
  simp [unary, add_comm]

/-- All ports are patched, with the input side always taken from the unchanged
old snapshot. The wire embedding and permutation give distinct output ports. -/
theorem updatePorts_physical {G : Library} {m n : ℕ} (w : Fin m ↪ Fin n)
    (p : Equiv.Perm (Fin m)) (A : Fin m → Matrix Bool Bool G.fixedField)
    (f : Fin n → Bool → G.fixedField) :
    updatePorts G p A (List.finRange m)
      (encodeVectors f, List.ofFn (fun j => (w j).val)) (encodeVectors f) =
      encodeVectors (ProductMachineFieldSemantics.patchFactors w f
        (fun j b => ∑ a : Bool, A (p.symm j) b a * f (w (p.symm j)) a)) := by
  classical
  rw [updatePorts_ofFn]
  apply congrArg List.ofFn
  funext k
  by_cases hk : ∃ j, w j = k
  · obtain ⟨j, rfl⟩ := hk
    have ht : Function.Injective (fun i => w (p i)) := w.injective.comp p.injective
    have he := updateFunctions_on (fun i => w (p i)) ht
      (fun i => unary G (A i) (f (w i) false, f (w i) true)) (List.finRange m)
      (fun i => (f i false, f i true)) (p.symm j) (List.mem_finRange _)
    simp only [Equiv.apply_symm_apply] at he
    rw [he, unary_pair]
    simp [ProductMachineFieldSemantics.patchFactors]
  · rw [updateFunctions_off]
    · simp [ProductMachineFieldSemantics.patchFactors, hk]
    · intro i hi he
      exact hk ⟨p i, he.symm⟩

/-- Exact list-state implementation of one actual placed gate. No semantic
assumption is added: the dynamic indices are the gate's literal ordered wires. -/
theorem gateStep_physical {G : Library} (D : ProductMachineFieldSemantics.LocalData G)
    {n : ℕ} (s : ProductMachineFieldSemantics.State G n) (g : PlacedGate G n) :
    gateStep G (D.perm g.gate) (D.scalar g.gate) (D.unary g.gate)
      (encodeState s, List.ofFn (fun j => (g.wires j).val)) =
      encodeState (ProductMachineFieldSemantics.step D s g) := by
  apply Prod.ext
  · rfl
  · exact updatePorts_physical g.wires (D.perm g.gate) (D.unary g.gate) s.2

end AmplitudeNorm.ProductMachinePlacement
