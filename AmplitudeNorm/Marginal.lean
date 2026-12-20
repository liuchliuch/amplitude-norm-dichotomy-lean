import AmplitudeNorm.CircuitTensor
import AmplitudeNorm.DaggerLibrary
import AmplitudeNorm.EncodingCircuit

/-!
# A marginal probability as one amplitude

A list of wire numbers specifies the measured subset. Repeated indices and
indices outside the circuit width have no effect. The output bits of the
instance prescribe the desired values on that subset.
-/
noncomputable section
namespace AmplitudeNorm.Marginal
open CircuitTensor RelationalOracle PlanarHom.Complexity

variable {G : Library}

def probability (i : Instance G) (S : List ℕ) : ℝ :=
  ∑ z : Bits i.width, if ∀ j : Fin i.width, j.val ∈ S → z j = i.output j
    then ‖i.circuit.amplitude i.input z‖ ^ 2 else 0

def codec (G : Library) := (circuitCodec G).prod BitEncoding.nat.list

/-- Use a fresh wire at a measured position and reuse the data wire elsewhere. -/
def route (n : ℕ) (S : List ℕ) : Fin n ↪ Fin (n+n) where
  toFun j := if j.val ∈ S then right n n j else left n n j
  inj' := by
    intro j k h
    dsimp only at h
    split_ifs at h <;> have t := congrArg Fin.val h <;>
      simp only [left, right, Function.Embedding.coeFn_mk, Fin.val_natAdd, Fin.val_castAdd] at t <;> omega

def mix {n : ℕ} (S : List ℕ) (x y : Bits n) : Bits n :=
  fun j => if j.val ∈ S then y j else x j

/-- Run the circuit on the first block, then apply its adjoint to the routed
wires. Inputs and outputs outside each gate's support remain unchanged. -/
def query (i : Instance G) (S : List ℕ) : Instance (DaggerLibrary.library G) :=
  let C := DaggerLibrary.embedCircuit i.circuit
  ⟨i.width + i.width,
   embed (left i.width i.width) C ++ embed (route i.width S) (DaggerLibrary.daggerCircuit C),
   join i.input i.output,
   join (mix S i.input i.output) (mix S i.output i.input)⟩

end AmplitudeNorm.Marginal
end
