import AmplitudeNorm.GadgetTensor

namespace AmplitudeNorm
namespace GadgetNetwork

/-- The identity wire bundle requires no gates or intermediate postselection. -/
def identity (G : Library) (n : ℕ) : Gadget G n n where
  width := n
  circuit := []
  inputPorts := Function.Embedding.refl _
  outputPorts := Function.Embedding.refl _
  initialBits := fun _ => false
  finalBits := fun _ => false

theorem fill_identity {n : ℕ} (base x : Bits n) :
    fillPorts (Function.Embedding.refl (Fin n)) base x = x := by
  funext i
  exact fillPorts_on_port _ base x i

@[simp] theorem identity_matrix (G : Library) (n : ℕ) : (identity G n).matrix = 1 := by
  classical
  ext y x
  change Circuit.amplitude ([] : Circuit G n)
    (fillPorts (Function.Embedding.refl _) (fun _ => false) x)
    (fillPorts (Function.Embedding.refl _) (fun _ => false) y) = _
  rw [fill_identity, fill_identity, Circuit.amplitude_nil]
  rfl

/-- Typed series-parallel syntax. This does not assert linearization of arbitrary DAGs. -/
inductive Network (G : Library) : ℕ → ℕ → Type where
  | identity (n : ℕ) : Network G n n
  | native {m n : ℕ} (T : Gadget G m n) : Network G m n
  | tensor {m n p q : ℕ} (A : Network G m n) (B : Network G p q) : Network G (m+p) (n+q)
  | compose {m n p : ℕ} (A : Network G m n) (B : Network G n p) : Network G m p

/-- Compilation produces one actual gadget with a single initial and final boundary. -/
noncomputable def compile {G : Library} {m n : ℕ} : Network G m n → Gadget G m n
  | .identity n => identity G n
  | .native T => T
  | .tensor A B => GadgetTensor.tensor (compile A) (compile B)
  | .compose A B => GadgetComposition.compose (compile A) (compile B)

/-- Independent ordinary matrix semantics of the typed network. -/
noncomputable def semantics {G : Library} {m n : ℕ} : Network G m n → Matrix (Bits n) (Bits m) ℂ
  | .identity _ => 1
  | .native T => T.matrix
  | .tensor A B => GadgetTensor.matrixTensor (semantics A) (semantics B)
  | .compose A B => semantics B * semantics A

/-- Sum of leaf widths, including identity-wire bundles. -/
def totalWidth {G : Library} {m n : ℕ} : Network G m n → ℕ
  | .identity n => n
  | .native T => T.width
  | .tensor A B => totalWidth A + totalWidth B
  | .compose A B => totalWidth A + totalWidth B

/-- Sum of all native leaf gate counts. -/
def totalGates {G : Library} {m n : ℕ} : Network G m n → ℕ
  | .identity _ => 0
  | .native T => T.circuit.length
  | .tensor A B => totalGates A + totalGates B
  | .compose A B => totalGates A + totalGates B

theorem compile_matrix {G : Library} {m n : ℕ} (N : Network G m n) :
    (compile N).matrix = semantics N := by
  induction N with
  | identity n => exact identity_matrix G n
  | native T => rfl
  | tensor A B ha hb =>
    change (GadgetTensor.tensor (compile A) (compile B)).matrix = _
    rw [GadgetTensor.tensor_matrix, ha, hb]
    rfl
  | compose A B ha hb =>
    change (GadgetComposition.compose (compile A) (compile B)).matrix = _
    rw [GadgetComposition.compose_matrix, ha, hb]
    rfl

@[simp] theorem compile_width {G : Library} {m n : ℕ} (N : Network G m n) :
    (compile N).width = totalWidth N := by
  induction N with
  | identity n => rfl
  | native T => rfl
  | tensor A B ha hb => exact congrArg₂ (· + ·) ha hb
  | compose A B ha hb => exact congrArg₂ (· + ·) ha hb

@[simp] theorem compile_length {G : Library} {m n : ℕ} (N : Network G m n) :
    (compile N).circuit.length = totalGates N := by
  induction N with
  | identity n => rfl
  | native T => rfl
  | tensor A B ha hb =>
    change (GadgetTensor.tensor (compile A) (compile B)).circuit.length = _
    rw [GadgetTensor.tensor_length, ha, hb]
    rfl
  | compose A B ha hb =>
    change (GadgetComposition.compose (compile A) (compile B)).circuit.length = _
    rw [GadgetComposition.compose_length, ha, hb]
    rfl

/-- One physical gadget realizes the full network with exact additive resource accounting. -/
theorem physical_realization {G : Library} {m n : ℕ} (N : Network G m n) :
    ∃ T : Gadget G m n, T.matrix = semantics N ∧
      T.width = totalWidth N ∧ T.circuit.length = totalGates N :=
  ⟨compile N, compile_matrix N, compile_width N, compile_length N⟩

end GadgetNetwork
end AmplitudeNorm
