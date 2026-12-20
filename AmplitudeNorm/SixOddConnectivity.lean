import AmplitudeNorm.ConditionalSectorControl
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Finite six-rail odd-parity two-bit connectivity. The finite certificates below are
checked by Lean's kernel (`decide`), without native-evaluation axioms. -/
namespace AmplitudeNorm.SixOddConnectivity
open SelectedSectorWords

abbrev Vertex := {x : Bits 6 // x ∈ sixOdd}

def distance (x y : Bits 6) : ℕ := (Finset.univ.filter (fun i => x i ≠ y i)).card

def graph : SimpleGraph Vertex where
  Adj x y := distance x.val y.val = 2
  symm := ⟨by intro x y h; simpa only [distance,ne_comm] using h⟩
  loopless := ⟨by intro x; simp [distance]⟩

instance : DecidableRel graph.Adj := fun x y => inferInstanceAs (Decidable (distance x.val y.val=2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem three_steps : ∀ x y : Vertex, ∃ a b : Vertex,
    (x=a ∨ graph.Adj x a) ∧ (a=b ∨ graph.Adj a b) ∧ (b=y ∨ graph.Adj b y) := by
  decide

theorem preconnected : graph.Preconnected := by
  intro x y
  obtain ⟨a,b,h1,h2,h3⟩ := three_steps x y
  have hr {u v : Vertex} (h : u=v ∨ graph.Adj u v) : graph.Reachable u v := by
    rcases h with rfl | h
    · exact SimpleGraph.Reachable.refl _
    · exact h.reachable
  exact (hr h1).trans ((hr h2).trans (hr h3))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge_flip : ∀ x y : Vertex, graph.Adj y x →
    ∃ a b : Fin 6, a ≠ b ∧ y.val a= !x.val a ∧
      y.val b= !x.val b ∧ ∀ i, i ≠ a → i ≠ b → y.val i=x.val i := by
  decide

instance : Nontrivial Vertex := ⟨by decide⟩

end AmplitudeNorm.SixOddConnectivity
