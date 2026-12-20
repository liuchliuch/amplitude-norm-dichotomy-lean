import AmplitudeNorm.GadgetComposition

namespace AmplitudeNorm
namespace GadgetTensor
open CircuitTensor CircuitUnitarity
/-- Ordered block sum of injective port placements. -/
def ports {m n a b : ℕ} (e : Fin m ↪ Fin a) (f : Fin n ↪ Fin b) :
    Fin (m+n) ↪ Fin (a+b) :=
  finSumFinEquiv.symm.toEmbedding.trans ((e.sumMap f).trans finSumFinEquiv.toEmbedding)

@[simp] theorem ports_left {m n a b : ℕ} (e : Fin m ↪ Fin a) (f : Fin n ↪ Fin b) (i : Fin m) :
    ports e f (left m n i) = left a b (e i) := by
  simp [ports, left]

@[simp] theorem ports_right {m n a b : ℕ} (e : Fin m ↪ Fin a) (f : Fin n ↪ Fin b) (i : Fin n) :
    ports e f (right m n i) = right a b (f i) := by
  simp [ports, right]

theorem ports_left_range {m n a b : ℕ} (e : Fin m ↪ Fin a) (f : Fin n ↪ Fin b) (i : Fin a) :
    left a b i ∈ Set.range (ports e f) ↔ i ∈ Set.range e := by
  constructor
  · rintro ⟨j, hj⟩
    revert hj
    refine Fin.addCases (fun k hk => ?_) (fun k hk => ?_) j
    · change ports e f (left m n k) = left a b i at hk
      rw [ports_left] at hk
      exact ⟨k, (left a b).injective hk⟩
    · change ports e f (right m n k) = left a b i at hk
      rw [ports_right] at hk
      exact False.elim (Set.disjoint_left.mp (left_right_disjoint a b) ⟨i, rfl⟩ ⟨f k, hk⟩)
  · rintro ⟨k, rfl⟩
    exact ⟨left m n k, ports_left e f k⟩

theorem ports_right_range {m n a b : ℕ} (e : Fin m ↪ Fin a) (f : Fin n ↪ Fin b) (i : Fin b) :
    right a b i ∈ Set.range (ports e f) ↔ i ∈ Set.range f := by
  constructor
  · rintro ⟨j, hj⟩
    revert hj
    refine Fin.addCases (fun k hk => ?_) (fun k hk => ?_) j
    · change ports e f (left m n k) = right a b i at hk
      rw [ports_left] at hk
      exact False.elim (Set.disjoint_left.mp (left_right_disjoint a b) ⟨e k, hk⟩ ⟨i, rfl⟩)
    · change ports e f (right m n k) = right a b i at hk
      rw [ports_right] at hk
      exact ⟨k, (right a b).injective hk⟩
  · rintro ⟨k, rfl⟩
    exact ⟨right m n k, ports_right e f k⟩

theorem fill_ports {m n a b : ℕ} (e : Fin m ↪ Fin a) (f : Fin n ↪ Fin b)
    (i : Bits a) (j : Bits b) (x : Bits m) (y : Bits n) :
    fillPorts (ports e f) (join i j) (join x y) =
      join (fillPorts e i x) (fillPorts f j y) := by
  apply bits_ext
  · funext k
    by_cases h : k ∈ Set.range e
    · obtain ⟨l, rfl⟩ := h
      change fillPorts (ports e f) (join i j) (join x y) (left a b (e l)) = _
      rw [← ports_left e f l, fillPorts_on_port]
      simp [join, left, fillPorts_on_port]
    · have hn : left a b k ∉ Set.range (ports e f) := by
        simpa only [ports_left_range] using h
      simp only [Function.comp_apply, fillPorts_off_port _ _ _ _ hn]
      simp [join, left, fillPorts_off_port _ _ _ _ h]
  · funext k
    by_cases h : k ∈ Set.range f
    · obtain ⟨l, rfl⟩ := h
      change fillPorts (ports e f) (join i j) (join x y) (right a b (f l)) = _
      rw [← ports_right e f l, fillPorts_on_port]
      simp [join, right, fillPorts_on_port]
    · have hn : right a b k ∉ Set.range (ports e f) := by
        simpa only [ports_right_range] using h
      simp only [Function.comp_apply, fillPorts_off_port _ _ _ _ hn]
      simp [join, right, fillPorts_off_port _ _ _ _ h]

/-- Parallel gadgets are a single actual circuit with disjoint private blocks. -/
def tensor {G : Library} {m n p q : ℕ} (T : Gadget G m n) (U : Gadget G p q) :
    Gadget G (m+p) (n+q) where
  width := T.width + U.width
  circuit := parallel T.circuit U.circuit
  inputPorts := ports T.inputPorts U.inputPorts
  outputPorts := ports T.outputPorts U.outputPorts
  initialBits := join T.initialBits U.initialBits
  finalBits := join T.finalBits U.finalBits

theorem tensor_matrix_join {G : Library} {m n p q : ℕ} (T : Gadget G m n) (U : Gadget G p q)
    (x : Bits m) (y : Bits n) (a : Bits p) (b : Bits q) :
    (tensor T U).matrix (join y b) (join x a) = T.matrix y x * U.matrix b a := by
  change (parallel T.circuit U.circuit).amplitude
    (fillPorts (ports T.inputPorts U.inputPorts) (join T.initialBits U.initialBits) (join x a))
    (fillPorts (ports T.outputPorts U.outputPorts) (join T.finalBits U.finalBits) (join y b)) = _
  rw [fill_ports, fill_ports, parallel_amplitude]
  rfl

@[simp] theorem tensor_width {G : Library} {m n p q : ℕ} (T : Gadget G m n) (U : Gadget G p q) :
    (tensor T U).width = T.width + U.width := rfl

@[simp] theorem tensor_length {G : Library} {m n p q : ℕ} (T : Gadget G m n) (U : Gadget G p q) :
    (tensor T U).circuit.length = T.circuit.length + U.circuit.length := parallel_length _ _

/-- Rectangular tensor semantics under the canonical ordered splitting of bits. -/
noncomputable def matrixTensor {m n p q : ℕ} (A : Matrix (Bits n) (Bits m) ℂ)
    (B : Matrix (Bits q) (Bits p) ℂ) : Matrix (Bits (n+q)) (Bits (m+p)) ℂ :=
  fun y x => A (y ∘ left n q) (x ∘ left m p) * B (y ∘ right n q) (x ∘ right m p)

theorem tensor_matrix {G : Library} {m n p q : ℕ} (T : Gadget G m n) (U : Gadget G p q) :
    (tensor T U).matrix = matrixTensor T.matrix U.matrix := by
  ext y x
  have h := tensor_matrix_join T U (x ∘ left m p) (y ∘ left n q)
    (x ∘ right m p) (y ∘ right n q)
  simpa only [join_split, matrixTensor] using h

end GadgetTensor
end AmplitudeNorm
