import AmplitudeNorm.GadgetNetwork
import Mathlib.Logic.Equiv.Fintype

namespace AmplitudeNorm
namespace LiveWireNetwork
open CircuitTensor

/-- Boundary wire permutations only rename ports; they do not add SWAP gates. -/
def reindex {G : Library} {m n : ℕ} (T : Gadget G m n)
    (input : Equiv.Perm (Fin m)) (output : Equiv.Perm (Fin n)) : Gadget G m n where
  width := T.width
  circuit := T.circuit
  inputPorts := input.symm.toEmbedding.trans T.inputPorts
  outputPorts := output.symm.toEmbedding.trans T.outputPorts
  initialBits := T.initialBits
  finalBits := T.finalBits

theorem fill_reindex {m n : ℕ} (e : Fin m ↪ Fin n) (σ : Equiv.Perm (Fin m))
    (base : Bits n) (x : Bits m) :
    fillPorts (σ.symm.toEmbedding.trans e) base x = fillPorts e base (x ∘ σ) := by
  funext i
  by_cases h : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := h
    have he : e j = (σ.symm.toEmbedding.trans e) (σ j) := by simp
    rw [he, fillPorts_on_port, ← he, fillPorts_on_port]
    rfl
  · have hn : i ∉ Set.range (σ.symm.toEmbedding.trans e) := by
      rintro ⟨j, rfl⟩
      exact h ⟨σ.symm j, rfl⟩
    rw [fillPorts_off_port _ _ _ _ h, fillPorts_off_port _ _ _ _ hn]

theorem reindex_matrix {G : Library} {m n : ℕ} (T : Gadget G m n)
    (input : Equiv.Perm (Fin m)) (output : Equiv.Perm (Fin n)) (x : Bits m) (y : Bits n) :
    (reindex T input output).matrix y x = T.matrix (y ∘ output) (x ∘ input) := by
  change T.circuit.amplitude
    (fillPorts (input.symm.toEmbedding.trans T.inputPorts) T.initialBits x)
    (fillPorts (output.symm.toEmbedding.trans T.outputPorts) T.finalBits y) = _
  rw [fill_reindex, fill_reindex]
  rfl

/-- Every ordered injection into the live bundle can be completed to a permutation. -/
theorem placement_extends {m k : ℕ} (e : Fin m ↪ Fin (m+k)) :
    ∃ σ : Equiv.Perm (Fin (m+k)), ∀ i, σ (left m k i) = e i :=
  Equiv.Perm.exists_extending_pair (left m k) e (left m k).injective e.injective

/-- Noncomputable finite routing choice; no runtime bound for finding it is claimed. -/
noncomputable def placementPermutation {m k : ℕ} (e : Fin m ↪ Fin (m+k)) :
    Equiv.Perm (Fin (m+k)) := Classical.choose (placement_extends e)

@[simp] theorem placementPermutation_on {m k : ℕ} (e : Fin m ↪ Fin (m+k)) (i : Fin m) :
    placementPermutation e (left m k i) = e i := Classical.choose_spec (placement_extends e) i

/-- One operation on arbitrary ordered live ports, with k untouched bypass wires.
The input and output permutations also specify how bypass wires are identified. -/
structure Step (G : Library) (a b : ℕ) where
  inputs : ℕ
  outputs : ℕ
  bypass : ℕ
  input_eq : a = inputs + bypass
  output_eq : b = outputs + bypass
  gadget : Gadget G inputs outputs
  inputOrder : Fin (inputs+bypass) ≃ Fin a
  outputOrder : Fin (outputs+bypass) ≃ Fin b

/-- Transport boundary arities through arbitrary wire equivalences, without gates. -/
def rewire {G : Library} {m n a b : ℕ} (T : Gadget G m n)
    (input : Fin m ≃ Fin a) (output : Fin n ≃ Fin b) : Gadget G a b where
  width := T.width
  circuit := T.circuit
  inputPorts := input.symm.toEmbedding.trans T.inputPorts
  outputPorts := output.symm.toEmbedding.trans T.outputPorts
  initialBits := T.initialBits
  finalBits := T.finalBits

theorem fill_rewire {m n a : ℕ} (e : Fin m ↪ Fin n) (σ : Fin m ≃ Fin a)
    (base : Bits n) (x : Bits a) :
    fillPorts (σ.symm.toEmbedding.trans e) base x = fillPorts e base (x ∘ σ) := by
  funext i
  by_cases h : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := h
    have he : e j = (σ.symm.toEmbedding.trans e) (σ j) := by simp
    rw [he, fillPorts_on_port, ← he, fillPorts_on_port]
    rfl
  · have hn : i ∉ Set.range (σ.symm.toEmbedding.trans e) := by
      rintro ⟨j, rfl⟩
      exact h ⟨σ.symm j, rfl⟩
    rw [fillPorts_off_port _ _ _ _ h, fillPorts_off_port _ _ _ _ hn]

theorem rewire_matrix {G : Library} {m n a b : ℕ} (T : Gadget G m n)
    (input : Fin m ≃ Fin a) (output : Fin n ≃ Fin b) (x : Bits a) (y : Bits b) :
    (rewire T input output).matrix y x = T.matrix (y ∘ output) (x ∘ input) := by
  change T.circuit.amplitude
    (fillPorts (input.symm.toEmbedding.trans T.inputPorts) T.initialBits x)
    (fillPorts (output.symm.toEmbedding.trans T.outputPorts) T.finalBits y) = _
  rw [fill_rewire, fill_rewire]
  rfl

def Step.compile {G : Library} {a b : ℕ} (s : Step G a b) : Gadget G a b :=
  rewire (GadgetTensor.tensor s.gadget (GadgetNetwork.identity G s.bypass)) s.inputOrder s.outputOrder

/-- Direct live-wire semantics: evaluate the selected gadget and require bypass bits unchanged. -/
noncomputable def Step.matrix {G : Library} {a b : ℕ} (s : Step G a b) : Matrix (Bits b) (Bits a) ℂ :=
  fun y x => s.gadget.matrix
    ((y ∘ s.outputOrder) ∘ left s.outputs s.bypass)
    ((x ∘ s.inputOrder) ∘ left s.inputs s.bypass) *
    (1 : QMatrix s.bypass)
      ((y ∘ s.outputOrder) ∘ right s.outputs s.bypass)
      ((x ∘ s.inputOrder) ∘ right s.inputs s.bypass)

theorem Step.compile_matrix {G : Library} {a b : ℕ} (s : Step G a b) : s.compile.matrix = s.matrix := by
  ext y x
  rw [Step.compile, rewire_matrix, GadgetTensor.tensor_matrix, GadgetNetwork.identity_matrix]
  rfl

@[simp] theorem Step.compile_width {G : Library} {a b : ℕ} (s : Step G a b) :
    s.compile.width = s.gadget.width + s.bypass := rfl

@[simp] theorem Step.compile_length {G : Library} {a b : ℕ} (s : Step G a b) :
    s.compile.circuit.length = s.gadget.circuit.length := by
  change (GadgetTensor.tensor s.gadget (GadgetNetwork.identity G s.bypass)).circuit.length = _
  rw [GadgetTensor.tensor_length]
  exact Nat.add_zero _

/-- An independent typed list of already ordered live-wire operations.
It cannot express feedback, traces, or consuming a wire twice within one operation. -/
inductive Schedule (G : Library) : ℕ → ℕ → Type where
  | nil (n : ℕ) : Schedule G n n
  | cons {a b c : ℕ} (step : Step G a b) (rest : Schedule G b c) : Schedule G a c

noncomputable def Schedule.compile {G : Library} {a b : ℕ} : Schedule G a b → Gadget G a b
  | .nil n => GadgetNetwork.identity G n
  | .cons s rest => GadgetComposition.compose s.compile rest.compile

noncomputable def Schedule.matrix {G : Library} {a b : ℕ} : Schedule G a b → Matrix (Bits b) (Bits a) ℂ
  | .nil _ => 1
  | .cons s rest => rest.matrix * s.matrix

def Schedule.totalWidth {G : Library} {a b : ℕ} : Schedule G a b → ℕ
  | .nil n => n
  | .cons s rest => s.gadget.width + s.bypass + rest.totalWidth

def Schedule.totalGates {G : Library} {a b : ℕ} : Schedule G a b → ℕ
  | .nil _ => 0
  | .cons s rest => s.gadget.circuit.length + rest.totalGates

theorem Schedule.compile_matrix {G : Library} {a b : ℕ} (S : Schedule G a b) :
    S.compile.matrix = S.matrix := by
  induction S with
  | nil n => exact GadgetNetwork.identity_matrix G n
  | cons s rest ih =>
    change (GadgetComposition.compose s.compile rest.compile).matrix = _
    rw [GadgetComposition.compose_matrix, Step.compile_matrix, ih]
    rfl

@[simp] theorem Schedule.compile_width {G : Library} {a b : ℕ} (S : Schedule G a b) :
    S.compile.width = S.totalWidth := by
  induction S with
  | nil n => rfl
  | cons s rest ih =>
    change s.compile.width + rest.compile.width = _
    rw [Step.compile_width, ih]
    rfl

@[simp] theorem Schedule.compile_length {G : Library} {a b : ℕ} (S : Schedule G a b) :
    S.compile.circuit.length = S.totalGates := by
  induction S with
  | nil n => rfl
  | cons s rest ih =>
    change (GadgetComposition.compose s.compile rest.compile).circuit.length = _
    rw [GadgetComposition.compose_length, Step.compile_length, ih]
    rfl

/-- Arbitrary selected input and output injections, completed by ordered bypass wiring. -/
noncomputable def Step.placed {G : Library} {m n k : ℕ} (T : Gadget G m n)
    (input : Fin m ↪ Fin (m+k)) (output : Fin n ↪ Fin (n+k)) : Step G (m+k) (n+k) where
  inputs := m
  outputs := n
  bypass := k
  input_eq := rfl
  output_eq := rfl
  gadget := T
  inputOrder := placementPermutation input
  outputOrder := placementPermutation output

theorem Step.placed_matrix {G : Library} {m n k : ℕ} (T : Gadget G m n)
    (input : Fin m ↪ Fin (m+k)) (output : Fin n ↪ Fin (n+k))
    (x : Bits (m+k)) (y : Bits (n+k)) :
    (Step.placed T input output).matrix y x = T.matrix (y ∘ output) (x ∘ input) *
      (1 : QMatrix k) (y ∘ placementPermutation output ∘ right n k)
        (x ∘ placementPermutation input ∘ right m k) := by
  have hi : (x ∘ placementPermutation input) ∘ left m k = x ∘ input := by
    funext i
    simp only [Function.comp_apply, placementPermutation_on]
  have ho : (y ∘ placementPermutation output) ∘ left n k = y ∘ output := by
    funext i
    simp only [Function.comp_apply, placementPermutation_on]
  change T.matrix ((y ∘ placementPermutation output) ∘ left n k)
    ((x ∘ placementPermutation input) ∘ left m k) * _ = _
  rw [hi, ho]
  rfl

/-- Creation of a specified computational-basis bundle, requiring no gates. -/
def prepare (G : Library) {n : ℕ} (bits : Bits n) : Gadget G 0 n where
  width := n
  circuit := []
  inputPorts := Function.Embedding.ofIsEmpty
  outputPorts := Function.Embedding.refl _
  initialBits := bits
  finalBits := bits

/-- Consumption by computational-basis postselection, postponed by schedule compilation. -/
def postselect (G : Library) {n : ℕ} (bits : Bits n) : Gadget G n 0 where
  width := n
  circuit := []
  inputPorts := Function.Embedding.refl _
  outputPorts := Function.Embedding.ofIsEmpty
  initialBits := bits
  finalBits := bits

theorem fill_empty {n : ℕ} (base : Bits n) (x : Bits 0) :
    fillPorts (Function.Embedding.ofIsEmpty : Fin 0 ↪ Fin n) base x = base := by
  funext i
  apply fillPorts_off_port
  rintro ⟨j, _⟩
  exact Fin.elim0 j

theorem prepare_matrix (G : Library) {n : ℕ} (bits : Bits n) (x : Bits 0) (y : Bits n) :
    (prepare G bits).matrix y x = if y = bits then 1 else 0 := by
  classical
  change Circuit.amplitude ([] : Circuit G n)
    (fillPorts Function.Embedding.ofIsEmpty bits x)
    (fillPorts (Function.Embedding.refl _) bits y) = _
  rw [fill_empty, GadgetNetwork.fill_identity, Circuit.amplitude_nil]

theorem postselect_matrix (G : Library) {n : ℕ} (bits : Bits n) (x : Bits n) (y : Bits 0) :
    (postselect G bits).matrix y x = if bits = x then 1 else 0 := by
  classical
  change Circuit.amplitude ([] : Circuit G n)
    (fillPorts (Function.Embedding.refl _) bits x)
    (fillPorts Function.Embedding.ofIsEmpty bits y) = _
  rw [fill_empty, GadgetNetwork.fill_identity, Circuit.amplitude_nil]

/-- Lower the ordered live-wire program to the already verified typed network syntax.
Each routed step is an explicitly constructed physical leaf, not a realizability axiom. -/
def Schedule.toNetwork {G : Library} {a b : ℕ} : Schedule G a b → GadgetNetwork.Network G a b
  | .nil n => .identity n
  | .cons s rest => .compose (.native s.compile) rest.toNetwork

theorem Schedule.toNetwork_semantics {G : Library} {a b : ℕ} (S : Schedule G a b) :
    GadgetNetwork.semantics S.toNetwork = S.matrix := by
  induction S with
  | nil n => rfl
  | cons s rest ih =>
    change GadgetNetwork.semantics rest.toNetwork * s.compile.matrix = _
    rw [ih, Step.compile_matrix]
    rfl

theorem Schedule.physical_realization {G : Library} {a b : ℕ} (S : Schedule G a b) :
    ∃ T : Gadget G a b, T.matrix = S.matrix ∧
      T.width = S.totalWidth ∧ T.circuit.length = S.totalGates :=
  ⟨S.compile, S.compile_matrix, S.compile_width, S.compile_length⟩

end LiveWireNetwork
end AmplitudeNorm
