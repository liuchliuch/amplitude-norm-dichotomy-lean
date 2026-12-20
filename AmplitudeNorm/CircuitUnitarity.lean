import AmplitudeNorm.PhysicalModel

/-! # Unitarity of literal ordered gate placements and circuits
The lifting operation below is exactly the physical unchanged-wire semantics.
Its multiplication law is proved by summing over the selected port bits. -/
namespace AmplitudeNorm
namespace CircuitUnitarity

 def SameOutside {m n : ℕ} (ports : Fin m ↪ Fin n) (x y : Bits n) : Prop :=
  ∀ i, i ∉ Set.range ports → x i = y i

 noncomputable instance {m n : ℕ} (ports : Fin m ↪ Fin n) (x y : Bits n) :
    Decidable (SameOutside ports x y) := Classical.propDecidable _

 theorem sameOutside_symm {m n : ℕ} {ports : Fin m ↪ Fin n} {x y : Bits n}
    (h : SameOutside ports x y) : SameOutside ports y x := fun i hi => (h i hi).symm

 theorem sameOutside_trans {m n : ℕ} {ports : Fin m ↪ Fin n} {x y z : Bits n}
    (h : SameOutside ports x y) (k : SameOutside ports y z) :
    SameOutside ports x z := fun i hi => (h i hi).trans (k i hi)

 theorem fill_comp {m n : ℕ} (ports : Fin m ↪ Fin n) (x : Bits n) (a : Bits m) :
    fillPorts ports x a ∘ ports = a := by
  funext j
  exact fillPorts_on_port ports x a j

 theorem fill_recover {m n : ℕ} (ports : Fin m ↪ Fin n) (x y : Bits n)
    (h : SameOutside ports y x) : fillPorts ports x (y ∘ ports) = y := by
  funext i
  by_cases hi : i ∈ Set.range ports
  · obtain ⟨j, rfl⟩ := hi
    exact fillPorts_on_port ports x (y ∘ ports) j
  · rw [fillPorts_off_port _ _ _ i hi]
    exact (h i hi).symm

 theorem sum_selected_bits {m n : ℕ} (ports : Fin m ↪ Fin n) (x : Bits n)
    (f : Bits m → ℂ) :
    (∑ y : Bits n, if SameOutside ports y x then f (y ∘ ports) else 0) = ∑ a, f a := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij' (fun y _ => y ∘ ports) (fun a _ => fillPorts ports x a)
  · intro y hy; exact Finset.mem_univ _
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun i hi => fillPorts_off_port _ _ _ i hi
  · intro y hy
    exact fill_recover ports x y (Finset.mem_filter.mp hy).2
  · intro a ha; exact fill_comp ports x a
  · intro y hy; rfl

 noncomputable def liftMatrix {m n : ℕ} (ports : Fin m ↪ Fin n)
    (U : QMatrix m) : QMatrix n := fun y x =>
      if SameOutside ports y x then U (y ∘ ports) (x ∘ ports) else 0

 theorem lift_mul {m n : ℕ} (ports : Fin m ↪ Fin n) (U V : QMatrix m) :
    liftMatrix ports (U * V) = liftMatrix ports U * liftMatrix ports V := by
  classical
  ext z x
  simp only [Matrix.mul_apply, liftMatrix]
  by_cases hzx : SameOutside ports z x
  · rw [ite_eq_left hzx]
    rw [← sum_selected_bits ports x (fun a => U (z ∘ ports) a * V a (x ∘ ports))]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases hyx : SameOutside ports y x
    · have hzy := sameOutside_trans hzx (sameOutside_symm hyx)
      simp [hyx, hzy]
    · simp [hyx]
  · rw [ite_eq_right hzx]
    symm
    apply Finset.sum_eq_zero
    intro y hy
    by_cases hzy : SameOutside ports z y
    · have hyx : ¬ SameOutside ports y x := fun h => hzx (sameOutside_trans hzy h)
      simp [hyx]
    · simp [hzy]

 theorem lift_star {m n : ℕ} (ports : Fin m ↪ Fin n) (U : QMatrix m) :
    liftMatrix ports U.conjTranspose = (liftMatrix ports U).conjTranspose := by
  classical
  ext y x
  simp only [liftMatrix, Matrix.conjTranspose_apply]
  by_cases h : SameOutside ports y x
  · simp [h, sameOutside_symm h]
  · have hx : ¬ SameOutside ports x y := fun k => h (sameOutside_symm k)
    simp [h, hx]

 theorem lift_one {m n : ℕ} (ports : Fin m ↪ Fin n) :
    liftMatrix ports (1 : QMatrix m) = 1 := by
  classical
  ext y x
  simp only [liftMatrix, Matrix.one_apply]
  by_cases h : y = x
  · subst y
    simp [SameOutside]
  · have hnot : ¬ (SameOutside ports y x ∧ y ∘ ports = x ∘ ports) := by
      rintro ⟨hoff, hon⟩
      apply h
      funext i
      by_cases hi : i ∈ Set.range ports
      · obtain ⟨j, rfl⟩ := hi
        exact congrFun hon j
      · exact hoff i hi
    by_cases hoff : SameOutside ports y x
    · have hon : y ∘ ports ≠ x ∘ ports := fun k => hnot ⟨hoff, k⟩
      simp [h, hoff, hon]
    · simp [h, hoff]

 theorem placed_eq_lift {G : Library} {n : ℕ} (p : PlacedGate G n) :
    p.matrix = liftMatrix p.wires (G.matrix p.gate) := by
  classical
  ext y x
  simp only [PlacedGate.matrix, liftMatrix, SameOutside]
  split_ifs <;> simp_all

 theorem placed_left_unitary {G : Library} {n : ℕ} (p : PlacedGate G n) :
    p.matrix.conjTranspose * p.matrix = 1 := by
  rw [placed_eq_lift]
  rw [← lift_star, ← lift_mul, G.left_unitary, lift_one]

 theorem placed_right_unitary {G : Library} {n : ℕ} (p : PlacedGate G n) :
    p.matrix * p.matrix.conjTranspose = 1 := by
  rw [placed_eq_lift]
  rw [← lift_star, ← lift_mul, G.right_unitary, lift_one]

 theorem circuit_left_unitary {G : Library} {n : ℕ} (C : Circuit G n) :
    C.eval.conjTranspose * C.eval = 1 := by
  induction C with
  | nil => simp [Circuit.eval]
  | cons p ps ih =>
    simp only [Circuit.eval_cons, Matrix.conjTranspose_mul]
    calc
      _ = p.matrix.conjTranspose * ((Circuit.eval ps).conjTranspose * Circuit.eval ps) *
          p.matrix := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [ih, Matrix.mul_one, placed_left_unitary]

 theorem circuit_right_unitary {G : Library} {n : ℕ} (C : Circuit G n) :
    C.eval * C.eval.conjTranspose = 1 := by
  induction C with
  | nil => simp [Circuit.eval]
  | cons p ps ih =>
    simp only [Circuit.eval_cons, Matrix.conjTranspose_mul]
    calc
      _ = Circuit.eval ps * (p.matrix * p.matrix.conjTranspose) *
          (Circuit.eval ps).conjTranspose := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [placed_right_unitary, Matrix.mul_one, ih]

end CircuitUnitarity
end AmplitudeNorm
