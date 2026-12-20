import AmplitudeNorm.CountingReferenceGates
import AmplitudeNorm.CircuitTensor

/-! Actual layers of the reference Hadamard gate and their uniform amplitudes. -/
noncomputable section
namespace AmplitudeNorm.CountingHadamardLayer
open CountingReferenceGates CircuitTensor

def gateH : PlacedGate library 1 := ⟨0, Function.Embedding.refl _⟩
def singleH : Circuit library 1 := [gateH]

 theorem gateH_matrix : gateH.matrix = hadamard := by
  classical
  ext y x
  unfold PlacedGate.matrix
  have h : ∀ i : Fin 1, i ∉ Set.range gateH.wires → y i = x i := by
    intro i hi
    exact False.elim (hi ⟨i, rfl⟩)
  rw [ite_eq_left h]
  rfl

 theorem singleH_eval : singleH.eval = hadamard := by
  simp [singleH, Circuit.eval, gateH_matrix]

 def layer : (n : ℕ) → Circuit library n
  | 0 => []
  | n+1 => parallel (layer n) singleH

@[simp] theorem layer_length (n : ℕ) : (layer n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [layer, ih, singleH]

 theorem join_false {n m : ℕ} :
    join (fun _ : Fin n => false) (fun _ : Fin m => false) = (fun _ => false) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [join]

 theorem singleH_zero_column (y : Bits 1) :
    singleH.amplitude (fun _ => false) y = hscale := by
  rw [Circuit.amplitude, singleH_eval, hadamard_zero_column]

 theorem singleH_zero_row (x : Bits 1) :
    singleH.amplitude x (fun _ => false) = hscale := by
  rw [Circuit.amplitude, singleH_eval, hadamard_zero_row]

/-- Every basis output has the same amplitude, using exactly n native H gates. -/
theorem layer_zero_column (n : ℕ) (y : Bits n) :
    (layer n).amplitude (fun _ => false) y = hscale ^ n := by
  induction n with
  | zero => simp [layer, Circuit.amplitude_nil, Subsingleton.elim y (fun _ => false)]
  | succ n ih =>
    rw [layer, ← join_false (n := n) (m := 1), ← join_split y, parallel_amplitude,
      ih, singleH_zero_column, pow_succ]

/-- The final all-zero postselection has the same uniform amplitude. -/
theorem layer_zero_row (n : ℕ) (x : Bits n) :
    (layer n).amplitude x (fun _ => false) = hscale ^ n := by
  induction n with
  | zero => simp [layer, Circuit.amplitude_nil, Subsingleton.elim x (fun _ => false)]
  | succ n ih =>
    rw [layer, ← join_false (n := n) (m := 1), ← join_split x, parallel_amplitude,
      ih, singleH_zero_row, pow_succ]

end AmplitudeNorm.CountingHadamardLayer
