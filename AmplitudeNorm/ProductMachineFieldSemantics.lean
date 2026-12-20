import AmplitudeNorm.ProductMachineField
import AmplitudeNorm.ProductMachineSemantics
import AmplitudeNorm.TargetStatement

/-! A literal local-vector evaluator entirely over the original fixed field.
This is an algebraic algorithm and correctness proof, not a bit-cost claim. -/
namespace AmplitudeNorm.ProductMachineFieldSemantics
open scoped BigOperators

structure LocalData (G : Library) where
  perm : ∀ g, Equiv.Perm (Fin (G.arity g))
  scalar : Fin G.gateCount → G.fixedField
  unary : ∀ g, Fin (G.arity g) → Matrix Bool Bool G.fixedField
  entries : ∀ g y x, G.matrix g y x = (scalar g : ℂ) *
    ∏ i, (unary g i (y (perm g i)) (x i) : ℂ)

/-- All constants are chosen once for the fixed finite gate library. -/
noncomputable def localData (G : Library)
    (h : ∀ g, IsProductPreserving (G.matrix g)) : LocalData G := by
  classical
  choose p c A hc he using (fun g => ProductMachineField.library_gate_over_fixedField G g (h g))
  exact ⟨p, c, A, he⟩

noncomputable def LocalData.toComplex {G : Library} (D : LocalData G) :
    ProductMachineSemantics.LocalData G where
  perm := D.perm
  scalar := fun g => D.scalar g
  unary := fun g i b a => D.unary g i b a
  entries := D.entries

abbrev State (G : Library) (n : ℕ) := G.fixedField × (Fin n → Bool → G.fixedField)

noncomputable def toComplex {G : Library} {n : ℕ} (s : State G n) :
    ProductMachineSemantics.State n := (s.1, fun i b => s.2 i b)

noncomputable def value {G : Library} {n : ℕ} (s : State G n) (x : Bits n) :
    G.fixedField := s.1 * ∏ i, s.2 i (x i)

noncomputable def patchFactors {G : Library} {m n : ℕ} (w : Fin m ↪ Fin n)
    (f : Fin n → Bool → G.fixedField) (h : Fin m → Bool → G.fixedField) :
    Fin n → Bool → G.fixedField :=
  fun i => if e : ∃ j, w j = i then h (Classical.choose e) else f i

noncomputable def step {G : Library} (D : LocalData G) {n : ℕ}
    (s : State G n) (g : PlacedGate G n) : State G n :=
  (D.scalar g.gate * s.1, patchFactors g.wires s.2 (fun j b =>
    ∑ a : Bool, D.unary g.gate ((D.perm g.gate).symm j) b a *
      s.2 (g.wires ((D.perm g.gate).symm j)) a))

noncomputable def run {G : Library} (D : LocalData G) {n : ℕ}
    (C : Circuit G n) (s : State G n) : State G n := C.foldl (step D) s

noncomputable def basisState {G : Library} {n : ℕ} (x : Bits n) : State G n :=
  (1, fun i b => if b = x i then 1 else 0)

@[simp] theorem coe_value {G : Library} {n : ℕ} (s : State G n) (x : Bits n) :
    (value s x : ℂ) = ProductMachineSemantics.value (toComplex s) x := by
  simp [value, ProductMachineSemantics.value, toComplex]

@[simp] theorem toComplex_step {G : Library} (D : LocalData G) {n : ℕ}
    (s : State G n) (g : PlacedGate G n) :
    toComplex (step D s g) = ProductMachineSemantics.step D.toComplex (toComplex s) g := by
  classical
  apply Prod.ext
  · simp [step, toComplex, ProductMachineSemantics.step, LocalData.toComplex]
  · funext i b
    simp only [step, toComplex, ProductMachineSemantics.step, LocalData.toComplex,
      patchFactors, ProductMachineSemantics.patchFactors]
    split <;> simp

@[simp] theorem toComplex_run {G : Library} (D : LocalData G) {n : ℕ}
    (C : Circuit G n) (s : State G n) :
    toComplex (run D C s) = ProductMachineSemantics.run D.toComplex C (toComplex s) := by
  induction C generalizing s with
  | nil => rfl
  | cons g gs ih =>
    change toComplex (run D gs (step D s g)) = _
    rw [ih, toComplex_step]
    rfl

@[simp] theorem toComplex_basisState {G : Library} {n : ℕ} (x : Bits n) :
    toComplex (basisState (G := G) x) = ProductMachineSemantics.basisState x := by
  classical
  apply Prod.ext
  · rfl
  · funext i b
    simp only [toComplex, basisState, ProductMachineSemantics.basisState]
    split <;> rfl

/-- The field-only fold evaluates the original physical circuit amplitude. -/
theorem amplitude_run {G : Library} (D : LocalData G) {n : ℕ}
    (C : Circuit G n) (x y : Bits n) :
    (value (run D C (basisState x)) y : ℂ) = C.amplitude x y := by
  rw [coe_value, toComplex_run, toComplex_basisState]
  exact ProductMachineSemantics.amplitude_run D.toComplex C x y

noncomputable def evaluate {G : Library} (D : LocalData G)
    (i : RelationalOracle.Instance G) : G.fixedField :=
  value (run D i.circuit (basisState i.input)) i.output

/-- Equality in the original field, not merely equality after projection. -/
theorem evaluate_eq_exactValue {G : Library} (D : LocalData G)
    (i : RelationalOracle.Instance G) : evaluate D i = TargetStatement.exactValue i := by
  apply Subtype.ext
  exact amplitude_run D i.circuit i.input i.output

/-- No premise beyond actual product preservation is needed to instantiate the
fixed-field evaluator. -/
theorem product_preserver_evaluate_exact (G : Library)
    (h : ∀ g, IsProductPreserving (G.matrix g)) (i : RelationalOracle.Instance G) :
    evaluate (localData G h) i = TargetStatement.exactValue i :=
  evaluate_eq_exactValue _ _

end AmplitudeNorm.ProductMachineFieldSemantics
