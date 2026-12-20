import AmplitudeNorm.PhysicalModel
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Boolean resource identities

These are exact linear-map identities, proved coefficientwise on every basis
vector. They identify COPY/AND/XOR networks with CNOT and Toffoli, but do not
assert that a library can prepare/extract those resources, or that a compiler
has polynomial machine runtime.
-/
namespace AmplitudeNorm.BooleanResources

noncomputable def functionMatrix {α β : Type*} (f : α → β) : Matrix β α ℂ := by
  classical
  exact fun y x => if y = f x then 1 else 0

theorem functionMatrix_comp {α β γ : Type*} [Fintype β]
    (f : α → β) (g : β → γ) :
    functionMatrix g * functionMatrix f = functionMatrix (g ∘ f) := by
  classical
  ext y x
  simp [Matrix.mul_apply, functionMatrix]

theorem functionMatrix_prod {α β γ δ : Type*}
    (f : α → β) (g : γ → δ) :
    functionMatrix (Prod.map f g) = (functionMatrix f).kronecker (functionMatrix g) := by
  classical
  ext y x
  rcases y with ⟨y₁,y₂⟩
  rcases x with ⟨x₁,x₂⟩
  by_cases h₁ : y₁ = f x₁ <;> by_cases h₂ : y₂ = g x₂ <;>
    simp [functionMatrix, h₁, h₂]

def copy : Bool → Bool × Bool := fun a => (a,a)
def andGate : Bool × Bool → Bool := fun x => x.1 && x.2
def xorGate : Bool × Bool → Bool := fun x => Bool.xor x.1 x.2

def cnot : Bool × Bool → Bool × Bool := fun x => (x.1, Bool.xor x.1 x.2)
def toffoli : Bool × (Bool × Bool) → Bool × (Bool × Bool) :=
  fun x => (x.1, (x.2.1, Bool.xor (x.1 && x.2.1) x.2.2))

def copyControl : Bool × Bool → (Bool × Bool) × Bool :=
  fun x => (copy x.1,x.2)
def xorCopiedControl : (Bool × Bool) × Bool → Bool × Bool :=
  fun x => (x.1.1, xorGate (x.1.2,x.2))

theorem cnot_network :
    functionMatrix xorCopiedControl * functionMatrix copyControl = functionMatrix cnot := by
  rw [functionMatrix_comp]
  rfl

def copyBothControls : Bool × (Bool × Bool) →
    (Bool × Bool) × ((Bool × Bool) × Bool) :=
  fun x => ((x.1,x.2.1),((x.1,x.2.1),x.2.2))
def andConsumedControls : (Bool × Bool) × ((Bool × Bool) × Bool) →
    (Bool × Bool) × (Bool × Bool) :=
  fun x => (x.1,(andGate x.2.1,x.2.2))
def xorTarget : (Bool × Bool) × (Bool × Bool) → Bool × (Bool × Bool) :=
  fun x => (x.1.1,(x.1.2,xorGate x.2))

theorem toffoli_network :
    functionMatrix xorTarget * functionMatrix andConsumedControls *
      functionMatrix copyBothControls = functionMatrix toffoli := by
  rw [functionMatrix_comp, functionMatrix_comp]
  rfl

/-- For arbitrary complex superpositions, not just selected classical inputs. -/
theorem cnot_network_on_vector (v : Bool × Bool → ℂ) :
    (functionMatrix xorCopiedControl).mulVec ((functionMatrix copyControl).mulVec v) =
      (functionMatrix cnot).mulVec v := by
  rw [Matrix.mulVec_mulVec, cnot_network]

/-- The Toffoli resource identity extends linearly to every complex input vector. -/
theorem toffoli_network_on_vector (v : Bool × (Bool × Bool) → ℂ) :
    (functionMatrix xorTarget).mulVec
      ((functionMatrix andConsumedControls).mulVec ((functionMatrix copyBothControls).mulVec v)) =
      (functionMatrix toffoli).mulVec v := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, toffoli_network]

end AmplitudeNorm.BooleanResources
