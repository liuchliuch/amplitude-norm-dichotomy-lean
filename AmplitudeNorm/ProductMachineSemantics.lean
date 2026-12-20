import AmplitudeNorm.LocalProductMatrices
import AmplitudeNorm.CircuitUnitarity

namespace AmplitudeNorm.ProductMachineSemantics
open scoped BigOperators
open CircuitUnitarity

noncomputable def patchFactors {m n : ℕ} (w : Fin m ↪ Fin n)
    (f : Fin n → Bool → ℂ) (h : Fin m → Bool → ℂ) : Fin n → Bool → ℂ :=
  fun i => if e : ∃ j, w j = i then h (Classical.choose e) else f i

@[simp] theorem patchFactors_on {m n : ℕ} (w : Fin m ↪ Fin n)
    (f : Fin n → Bool → ℂ) (h : Fin m → Bool → ℂ) (j : Fin m) :
    patchFactors w f h (w j) = h j := by
  classical
  simp [patchFactors]

@[simp] theorem patchFactors_off {m n : ℕ} (w : Fin m ↪ Fin n)
    (f : Fin n → Bool → ℂ) (h : Fin m → Bool → ℂ) (i : Fin n)
    (hi : i ∉ Set.range w) : patchFactors w f h i = f i := by
  classical
  simp only [Set.mem_range, not_exists] at hi
  simp [patchFactors, hi]

noncomputable def outsideProduct {m n : ℕ} (w : Fin m ↪ Fin n)
    (f : Fin n → Bool → ℂ) (x : Bits n) : ℂ :=
  ∏ i ∈ (Finset.univ.image w)ᶜ, f i (x i)

theorem product_split {m n : ℕ} (w : Fin m ↪ Fin n)
    (f : Fin n → Bool → ℂ) (x : Bits n) :
    (∏ i, f i (x i)) = outsideProduct w f x * ∏ j, f (w j) (x (w j)) := by
  classical
  have hp := Finset.prod_image (s := Finset.univ) (f := fun i => f i (x i)) w.injective.injOn
  rw [outsideProduct, ← hp]
  exact (Finset.prod_compl_mul_prod _ _).symm

theorem product_patch {m n : ℕ} (w : Fin m ↪ Fin n)
    (f : Fin n → Bool → ℂ) (h : Fin m → Bool → ℂ) (x : Bits n) :
    (∏ i, patchFactors w f h i (x i)) = outsideProduct w f x * ∏ j, h j (x (w j)) := by
  classical
  rw [product_split w]
  simp only [patchFactors_on]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  apply congrFun (patchFactors_off w f h i _) (x i)
  simpa using hi

/-- A literal placed gate acts on just its ordered local port vectors. -/
theorem placed_product_step {G : Library} {n : ℕ} (g : PlacedGate G n)
    (p : Equiv.Perm (Fin (G.arity g.gate))) (c d : ℂ)
    (A : Fin (G.arity g.gate) → Matrix Bool Bool ℂ)
    (f : Fin n → Bool → ℂ)
    (hG : ∀ y x, G.matrix g.gate y x = c * ∏ i, A i (y (p i)) (x i)) :
    g.matrix.mulVec (fun x => d * ∏ i, f i (x i)) =
      fun y => (c*d) * ∏ i, patchFactors g.wires f
        (fun j b => ∑ a : Bool, A (p.symm j) b a * f (g.wires (p.symm j)) a) i (y i) := by
  classical
  funext y
  have hs : g.matrix.mulVec (fun x => d * ∏ i, f i (x i)) y =
      (d * outsideProduct g.wires f y) *
        (G.matrix g.gate).mulVec (fun a => ∏ j, f (g.wires j) (a j)) (y ∘ g.wires) := by
    simp only [Matrix.mulVec, dotProduct, PlacedGate.matrix]
    rw [Finset.mul_sum]
    rw [← sum_selected_bits g.wires y (fun a =>
      (d * outsideProduct g.wires f y) * (G.matrix g.gate (y ∘ g.wires) a * ∏ j, f (g.wires j) (a j)))]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases ho : SameOutside g.wires x y
    · have ho' := sameOutside_symm ho
      simp only [SameOutside] at ho'
      rw [ite_eq_left ho, ite_eq_left ho']
      rw [product_split g.wires f x]
      have he : outsideProduct g.wires f x = outsideProduct g.wires f y := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [ho i (by simpa using hi)]
      rw [he]
      simp only [Function.comp_apply]

      ring
    · have ho' : ¬SameOutside g.wires y x := fun h => ho (sameOutside_symm h)
      simp only [SameOutside] at ho'
      rw [ite_eq_right ho, ite_eq_right ho']
      simp
  rw [hs, product_patch]
  have hl := LocalProductMatrices.mulVec_local_product (G.matrix g.gate) p c 1 A
    (fun j => f (g.wires j)) hG (y ∘ g.wires)
  simp only [one_mul, mul_one] at hl
  rw [hl]
  have hp := Equiv.prod_comp p (fun j => ∑ a : Bool,
    A (p.symm j) (y (g.wires j)) a * f (g.wires (p.symm j)) a)
  simp only [Equiv.symm_apply_apply] at hp
  rw [← hp]
  simp only [Function.comp_apply]
  ring

/-- Fixed local decomposition data; choices are made once for the finite library. -/
structure LocalData (G : Library) where
  perm : ∀ g, Equiv.Perm (Fin (G.arity g))
  scalar : Fin G.gateCount → ℂ
  unary : ∀ g, Fin (G.arity g) → Matrix Bool Bool ℂ
  entries : ∀ g y x, G.matrix g y x = scalar g * ∏ i, unary g i (y (perm g i)) (x i)

abbrev State (n : ℕ) := ℂ × (Fin n → Bool → ℂ)
noncomputable def value {n : ℕ} (s : State n) (x : Bits n) : ℂ := s.1 * ∏ i, s.2 i (x i)

/-- Only one scalar and two amplitudes per wire are stored. Each physical gate
uses four scalar products and two additions per port, and one scalar product. -/
noncomputable def step {G : Library} (D : LocalData G) {n : ℕ}
    (s : State n) (g : PlacedGate G n) : State n :=
  (D.scalar g.gate * s.1, patchFactors g.wires s.2 (fun j b =>
    ∑ a : Bool, D.unary g.gate ((D.perm g.gate).symm j) b a *
      s.2 (g.wires ((D.perm g.gate).symm j)) a))

theorem value_step {G : Library} (D : LocalData G) {n : ℕ}
    (s : State n) (g : PlacedGate G n) :
    value (step D s g) = g.matrix.mulVec (value s) :=
  (placed_product_step g (D.perm g.gate) (D.scalar g.gate) s.1
    (D.unary g.gate) s.2 (D.entries g.gate)).symm

noncomputable def run {G : Library} (D : LocalData G) {n : ℕ}
    (C : Circuit G n) (s : State n) : State n := C.foldl (step D) s

theorem value_run {G : Library} (D : LocalData G) {n : ℕ}
    (C : Circuit G n) (s : State n) : value (run D C s) = C.eval.mulVec (value s) := by
  induction C generalizing s with
  | nil => simp [run, Circuit.eval]
  | cons g gs ih =>
    change value (run D gs (step D s g)) = _
    rw [ih, value_step, Matrix.mulVec_mulVec]
    rfl

noncomputable def basisState {n : ℕ} (x : Bits n) : State n :=
  (1, fun i b => if b = x i then 1 else 0)

theorem value_basisState {n : ℕ} (x y : Bits n) :
    value (basisState x) y = if y = x then 1 else 0 := by
  classical
  simp only [value, basisState, one_mul, Fintype.prod_boole]
  simp only [funext_iff]
  split_ifs <;> rfl


/-- Exact original physical amplitude, computed by the local-vector fold. -/
theorem amplitude_run {G : Library} (D : LocalData G) {n : ℕ}
    (C : Circuit G n) (x y : Bits n) :
    value (run D C (basisState x)) y = C.amplitude x y := by
  rw [value_run]
  simp only [Matrix.mulVec, dotProduct, value_basisState]
  simp [Circuit.amplitude]

/-- Arithmetic-operation count of the displayed implementation. Final readout
uses one product per wire; circuit width never determines an exponential array. -/
def arithmeticCost {G : Library} {n : ℕ} (C : Circuit G n) : ℕ :=
  n + (C.map (fun g => 1 + 6 * G.arity g.gate)).sum

theorem arithmeticCost_bound {G : Library} {n : ℕ} (C : Circuit G n)
    (M : ℕ) (hM : ∀ g, G.arity g ≤ M) :
    arithmeticCost C ≤ n + C.length * (1 + 6*M) := by
  unfold arithmeticCost
  apply Nat.add_le_add_left
  induction C with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := hM g.gate
    nlinarith

end AmplitudeNorm.ProductMachineSemantics
