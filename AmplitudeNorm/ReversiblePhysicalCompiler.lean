import AmplitudeNorm.CountingReferenceGates
import AmplitudeNorm.ReversibleBooleanCompiler
import AmplitudeNorm.CircuitUnitarity

/-! The executable reversible compiler is realized by literal placements of the
fixed reference library. No matrix-valued operation is an extra gate. -/
namespace AmplitudeNorm.ReversibleBooleanCompiler
open BooleanResources CircuitUnitarity CountingReferenceGates

def onePort {n : ℕ} (a : Fin n) : Fin 1 ↪ Fin n where
  toFun _ := a
  inj' _ _ _ := Subsingleton.elim _ _

def twoPorts {n : ℕ} (a b : Fin n) (h : a ≠ b) : Fin 2 ↪ Fin n where
  toFun := ![a,b]
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

def threePorts {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : Fin 3 ↪ Fin n where
  toFun := ![a,b,c]
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

@[simp] theorem onePort_apply {n : ℕ} (a : Fin n) (i : Fin 1) : onePort a i = a := rfl
@[simp] theorem twoPorts_zero {n : ℕ} (a b : Fin n) (h : a ≠ b) : twoPorts a b h 0 = a := rfl
@[simp] theorem twoPorts_one {n : ℕ} (a b : Fin n) (h : a ≠ b) : twoPorts a b h 1 = b := rfl
@[simp] theorem threePorts_zero {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : threePorts a b c hab hac hbc 0 = a := rfl
@[simp] theorem threePorts_one {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : threePorts a b c hab hac hbc 1 = b := rfl
@[simp] theorem threePorts_two {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : threePorts a b c hab hac hbc 2 = c := rfl

noncomputable def Gate.physical {n : ℕ} : Gate n → PlacedGate library n
  | .flip t => ⟨2, onePort t⟩
  | .cx c t h => ⟨3, twoPorts c t h⟩
  | .ccx a b t hab hat hbt => ⟨1, threePorts a b t hab hat hbt⟩

noncomputable def physical {n : ℕ} (C : Program n) : Circuit library n := C.map Gate.physical

theorem lift_functionMatrix {m n : ℕ} (ports : Fin m ↪ Fin n) (f : Bits m → Bits m) :
    liftMatrix ports (functionMatrix f) =
      functionMatrix (fun x => fillPorts ports x (f (x ∘ ports))) := by
  classical
  ext y x
  have he : y = fillPorts ports x (f (x ∘ ports)) ↔
      SameOutside ports y x ∧ y ∘ ports = f (x ∘ ports) := by
    constructor
    · intro h; subst y
      exact ⟨fun i hi => fillPorts_off_port ports x _ i hi, fill_comp ports x _⟩
    · rintro ⟨ho,hon⟩
      rw [← hon]
      exact (fill_recover ports x y ho).symm
  simp only [liftMatrix, functionMatrix, he]
  split_ifs <;> simp_all

theorem fill_onePort {n : ℕ} (a : Fin n) (x : Bits n) (y : Bits 1) :
    fillPorts (onePort a) x y = Function.update x a (y 0) := by
  funext i
  by_cases hi : i = a
  · subst i
    simpa using fillPorts_on_port (onePort a) x y 0
  · rw [fillPorts_off_port]
    · simp [hi]
    · rintro ⟨j,hj⟩
      exact hi hj.symm

theorem fill_twoPorts {n : ℕ} (a b : Fin n) (hab : a ≠ b) (x : Bits n) (y : Bits 2) :
    fillPorts (twoPorts a b hab) x y =
      Function.update (Function.update x a (y 0)) b (y 1) := by
  funext i
  by_cases hia : i = a
  · subst i
    simpa [hab] using fillPorts_on_port (twoPorts a b hab) x y 0
  · by_cases hib : i = b
    · subst i
      simpa using fillPorts_on_port (twoPorts a b hab) x y 1
    · rw [fillPorts_off_port]
      · simp [hia, hib]
      · rintro ⟨j,hj⟩
        fin_cases j <;> simp_all

theorem fill_threePorts {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (x : Bits n) (y : Bits 3) :
    fillPorts (threePorts a b c hab hac hbc) x y =
      Function.update (Function.update (Function.update x a (y 0)) b (y 1)) c (y 2) := by
  funext i
  by_cases hia : i = a
  · subst i
    simpa [hab, hac] using fillPorts_on_port (threePorts a b c hab hac hbc) x y 0
  · by_cases hib : i = b
    · subst i
      simpa [hbc] using fillPorts_on_port (threePorts a b c hab hac hbc) x y 1
    · by_cases hic : i = c
      · subst i
        simpa using fillPorts_on_port (threePorts a b c hab hac hbc) x y 2
      · rw [fillPorts_off_port]
        · simp [hia, hib, hic]
        · rintro ⟨j,hj⟩
          fin_cases j <;> simp_all

theorem Gate.physical_matrix {n : ℕ} (g : Gate n) :
    g.physical.matrix = functionMatrix g.apply := by
  cases g with
  | flip t =>
    rw [placed_eq_lift]
    change liftMatrix (onePort t) (functionMatrix bitX) = _
    rw [lift_functionMatrix]
    congr 1
    funext x
    rw [fill_onePort]
    simp [bitX, Gate.apply]
  | cx c t h =>
    rw [placed_eq_lift]
    change liftMatrix (twoPorts c t h) (functionMatrix bitCNOT) = _
    rw [lift_functionMatrix]
    congr 1
    funext x
    rw [fill_twoPorts]
    simp [bitCNOT, Gate.apply]
  | ccx a b t hab hat hbt =>
    rw [placed_eq_lift]
    change liftMatrix (threePorts a b t hab hat hbt) (functionMatrix bitToffoli) = _
    rw [lift_functionMatrix]
    congr 1
    funext x
    rw [fill_threePorts]
    simp [bitToffoli, Gate.apply]

@[simp] theorem physical_length {n : ℕ} (C : Program n) : (physical C).length = C.length := by simp [physical]

/-- Exact linear-map correctness on all basis vectors and hence all superpositions. -/
theorem physical_eval {n : ℕ} (C : Program n) :
    (physical C).eval = functionMatrix (run C) := by
  induction C with
  | nil =>
    change 1 = functionMatrix id
    exact functionMatrix_id.symm
  | cons g gs ih =>
    change (physical gs).eval * g.physical.matrix = _
    rw [ih, g.physical_matrix, functionMatrix_comp]
    rfl

namespace Instance

noncomputable def circuit (c : Counting.CookLevin.Instance) : Circuit library (width c) :=
  physical (cleanEvaluator c)

@[simp] theorem circuit_length (c : Counting.CookLevin.Instance) :
    (circuit c).length = 22 * c.gates.length + 3 := by
  rw [circuit, physical_length, cleanEvaluator_length]

/-- The imported NOR evaluator is a concrete reference-library circuit. -/
theorem circuit_basis (c : Counting.CookLevin.Instance) (w : Bits c.arity) (y : Bits (width c)) :
    (circuit c).eval y (input c w) =
      if y = Function.update (input c w) (flagWire c) (c.eval (List.ofFn w)) then 1 else 0 := by
  rw [circuit, physical_eval]
  simp only [functionMatrix, cleanEvaluator_correct]

end Instance
end AmplitudeNorm.ReversibleBooleanCompiler
