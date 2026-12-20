import AmplitudeNorm.CircuitTensor

namespace AmplitudeNorm
namespace GadgetComposition
open CircuitTensor CircuitUnitarity

/-- Route each second-gadget input to the corresponding first-gadget output.
All other second-gadget wires occupy their fresh ordered block. -/
noncomputable def route {a b n : ℕ} (op : Fin n ↪ Fin a) (ip : Fin n ↪ Fin b) :
    Fin b ↪ Fin (a+b) := by
  classical
  refine ⟨fun i => if h : i ∈ Set.range ip then left a b (op (Classical.choose h))
    else right a b i, ?_⟩
  intro i j hij
  dsimp at hij
  split_ifs at hij with hi hj hj
  · have h := (left a b).injective hij
    have h' := op.injective h
    exact (Classical.choose_spec hi).symm.trans ((congrArg ip h').trans (Classical.choose_spec hj))
  · exact False.elim (Set.disjoint_left.mp (left_right_disjoint a b)
      ⟨op (Classical.choose hi), rfl⟩ ⟨j, hij.symm⟩)
  · exact False.elim (Set.disjoint_left.mp (left_right_disjoint a b)
      ⟨op (Classical.choose hj), rfl⟩ ⟨i, hij⟩)
  · exact (right a b).injective hij

@[simp] theorem route_on {a b n : ℕ} (op : Fin n ↪ Fin a) (ip : Fin n ↪ Fin b)
    (j : Fin n) : route op ip (ip j) = left a b (op j) := by
  classical
  simp [route]

theorem route_off {a b n : ℕ} (op : Fin n ↪ Fin a) (ip : Fin n ↪ Fin b)
    (i : Fin b) (hi : i ∉ Set.range ip) : route op ip i = right a b i := by
  classical
  change (if h : i ∈ Set.range ip then left a b (op (Classical.choose h)) else right a b i) = _
  exact dite_eq_right hi

theorem left_mem_route_iff {a b n : ℕ} (op : Fin n ↪ Fin a) (ip : Fin n ↪ Fin b)
    (i : Fin a) : left a b i ∈ Set.range (route op ip) ↔ i ∈ Set.range op := by
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : j ∈ Set.range ip
    · obtain ⟨k, rfl⟩ := h
      rw [route_on] at hj
      exact ⟨k, (left a b).injective hj⟩
    · rw [route_off op ip j h] at hj
      exact False.elim (Set.disjoint_left.mp (left_right_disjoint a b) ⟨i, rfl⟩ ⟨j, hj⟩)
  · rintro ⟨j, rfl⟩
    exact ⟨ip j, route_on op ip j⟩

theorem outside_route_join {a b n : ℕ} (op : Fin n ↪ Fin a) (ip : Fin n ↪ Fin b)
    (f z : Bits a) (i : Bits b) :
    SameOutside (route op ip) (join f i) (join z i) ↔ SameOutside op f z := by
  constructor
  · intro h j hj
    have hk : left a b j ∉ Set.range (route op ip) := by
      simpa only [left_mem_route_iff] using hj
    have he := h (left a b j) hk
    simpa [join, left] using he
  · intro h j
    refine Fin.addCases (fun k hk => ?_) (fun k hk => ?_) j
    · simp only [join, Fin.append_left]
      apply h k
      intro hx
      exact hk ((left_mem_route_iff op ip k).mpr hx)
    · simp [join]

theorem outside_fill {a b : ℕ} (e : Fin a ↪ Fin b) (base z : Bits b) (v : Bits a) :
    SameOutside e (fillPorts e base v) z ↔ SameOutside e base z := by
  constructor <;> intro h i hi <;> simpa only [fillPorts_off_port e base v i hi] using h i hi

theorem join_route {a b n : ℕ} (op : Fin n ↪ Fin a) (ip : Fin n ↪ Fin b)
    (z : Bits a) (i : Bits b) :
    join z i ∘ route op ip = fillPorts ip i (z ∘ op) := by
  funext j
  by_cases h : j ∈ Set.range ip
  · obtain ⟨k, rfl⟩ := h
    simp only [Function.comp_apply, route_on, fillPorts_on_port]
    simp [join, left]
  · simp only [Function.comp_apply, route_off op ip j h, fillPorts_off_port ip i (z ∘ op) j h]
    simp [join, right]

theorem fill_left {a b : ℕ} (f : Bits a) (i : Bits b) (z : Bits a) :
    fillPorts (left a b) (join f i) z = join z i := by
  apply bits_ext
  · simp only [fill_comp, join_left]
  · funext j
    have h : right a b j ∉ Set.range (left a b) := by
      intro hj
      exact Set.disjoint_left.mp (left_right_disjoint a b) hj ⟨j, rfl⟩
    simp only [Function.comp_apply, fillPorts_off_port _ _ _ _ h]
    simp [join, right]

theorem fill_nested {k a b : ℕ} (e : Fin a ↪ Fin b) (p : Fin k ↪ Fin a)
    (base : Bits b) (z : Bits a) (x : Bits k) :
    fillPorts (p.trans e) (fillPorts e base z) x = fillPorts e base (fillPorts p z x) := by
  funext i
  by_cases he : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := he
    by_cases hp : j ∈ Set.range p
    · obtain ⟨k, rfl⟩ := hp
      rw [show e (p k) = (p.trans e) k from rfl, fillPorts_on_port]
      rw [show (p.trans e) k = e (p k) from rfl, fillPorts_on_port, fillPorts_on_port]
    · have h : e j ∉ Set.range (p.trans e) := by
        rintro ⟨k, hk⟩
        exact hp ⟨k, e.injective hk⟩
      rw [fillPorts_off_port _ _ _ _ h, fillPorts_on_port, fillPorts_on_port,
        fillPorts_off_port _ _ _ _ hp]
  · have h : i ∉ Set.range (p.trans e) := by
      rintro ⟨k, rfl⟩
      exact he ⟨p k, rfl⟩
    rw [fillPorts_off_port _ _ _ _ h, fillPorts_off_port _ _ _ _ he, fillPorts_off_port _ _ _ _ he]

theorem mul_lift_entry {a b : ℕ} (e : Fin a ↪ Fin b) (A : QMatrix b) (W : QMatrix a)
    (y x : Bits b) :
    (A * liftMatrix e W) y x = ∑ z : Bits a, A y (fillPorts e x z) * W z (x ∘ e) := by
  classical
  rw [Matrix.mul_apply, ← sum_selected_bits e x]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases h : SameOutside e z x
  · simp only [liftMatrix, ite_eq_left h, fill_recover e x z h]
  · simp [liftMatrix, h]

/-- Exact contraction of the shared wires, summing only over their bits. -/
theorem routed_product_entry {a b n : ℕ} (op : Fin n ↪ Fin a) (ip : Fin n ↪ Fin b)
    (W : QMatrix a) (V : QMatrix b) (X F : Bits a) (I Y : Bits b) :
    (liftMatrix (route op ip) V * liftMatrix (left a b) W)
      (fillPorts (route op ip) (join F I) Y) (join X I) =
    ∑ z : Bits n, V Y (fillPorts ip I z) * W (fillPorts op F z) X := by
  classical
  rw [mul_lift_entry]
  simp only [fill_left, join_left]
  rw [← sum_selected_bits op F]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [liftMatrix, outside_fill, outside_route_join, fill_comp, join_route]
  by_cases h : SameOutside op z F
  · have h' := sameOutside_symm h
    simp only [ite_eq_left h, ite_eq_left h', fill_recover op F z h]
  · have h' : ¬ SameOutside op F z := fun hh => h (sameOutside_symm hh)
    simp [h, h']

/-- Actual sequential gate list; no inverse or auxiliary gate is introduced. -/
noncomputable def compose {G : Library} {m n p : ℕ} (T : Gadget G m n) (U : Gadget G n p) :
    Gadget G m p where
  width := T.width + U.width
  circuit := embed (left T.width U.width) T.circuit ++
    embed (route T.outputPorts U.inputPorts) U.circuit
  inputPorts := T.inputPorts.trans (left T.width U.width)
  outputPorts := U.outputPorts.trans (route T.outputPorts U.inputPorts)
  initialBits := join T.initialBits U.initialBits
  finalBits := fillPorts (route T.outputPorts U.inputPorts)
    (join T.finalBits U.initialBits) U.finalBits

theorem fill_left_nested {k a b : ℕ} (p : Fin k ↪ Fin a)
    (f : Bits a) (i : Bits b) (x : Bits k) :
    fillPorts (p.trans (left a b)) (join f i) x = join (fillPorts p f x) i := by
  calc
    _ = fillPorts (p.trans (left a b)) (fillPorts (left a b) (join f i) f) x := by
      rw [fill_left]
    _ = _ := by rw [fill_nested, fill_left]

/-- Literal sequential composition implements ordinary rectangular matrix multiplication.
Every ancilla is initialized at the beginning and postselected only at the final boundary. -/
theorem compose_matrix {G : Library} {m n p : ℕ} (T : Gadget G m n) (U : Gadget G n p) :
    (compose T U).matrix = U.matrix * T.matrix := by
  ext y x
  change Circuit.eval
      (embed (left T.width U.width) T.circuit ++
        embed (route T.outputPorts U.inputPorts) U.circuit)
      (fillPorts (U.outputPorts.trans (route T.outputPorts U.inputPorts))
        (fillPorts (route T.outputPorts U.inputPorts)
          (join T.finalBits U.initialBits) U.finalBits) y)
      (fillPorts (T.inputPorts.trans (left T.width U.width))
        (join T.initialBits U.initialBits) x) = _
  rw [Circuit.eval_append, embed_eval, embed_eval, fill_nested, fill_left_nested,
    routed_product_entry, Matrix.mul_apply]
  rfl

@[simp] theorem compose_width {G : Library} {m n p : ℕ} (T : Gadget G m n) (U : Gadget G n p) :
    (compose T U).width = T.width + U.width := rfl

@[simp] theorem compose_length {G : Library} {m n p : ℕ} (T : Gadget G m n) (U : Gadget G n p) :
    (compose T U).circuit.length = T.circuit.length + U.circuit.length := by
  simp [compose]

end GadgetComposition
end AmplitudeNorm
