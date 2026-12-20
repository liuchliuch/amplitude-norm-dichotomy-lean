import AmplitudeNorm.CircuitUnitarity
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace AmplitudeNorm
namespace AdjointClosure
open scoped Matrix.Norms.L2Operator

/-- Finite matrix unitaries form a genuinely compact group. -/
theorem unitary_isCompact (n : ℕ) : IsCompact (unitary (QMatrix n) : Set (QMatrix n)) := by
  apply Metric.isCompact_of_isClosed_isBounded isClosed_unitary
  apply (Metric.isBounded_closedBall (x := (0 : QMatrix n)) (r := 1)).subset
  intro U hU
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact le_of_eq (CStarRing.norm_coe_unitary ⟨U, hU⟩)

noncomputable instance unitary_compactSpace (n : ℕ) : CompactSpace (unitary (QMatrix n)) :=
  isCompact_iff_compactSpace.mp (unitary_isCompact n)

/-- No inverses are added as physical gates: this is topological closure only. -/
theorem adjoint_mem_closure_powers {n : ℕ} (U : QMatrix n)
    (hU : U.conjTranspose * U = 1) (hU' : U * U.conjTranspose = 1) :
    U.conjTranspose ∈ closure (Set.range (fun t : ℕ => U ^ t)) := by
  let u : unitary (QMatrix n) := ⟨U, hU, hU'⟩
  have hu : u⁻¹ ∈ closure (Set.range (fun t : ℕ => u ^ t)) := by
    rw [← closure_range_zpow_eq_pow]
    exact subset_closure ⟨-1, by simp⟩
  have hv := mem_closure_image continuous_subtype_val.continuousAt hu
  convert hv using 1
  congr 1
  ext V
  simp only [Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨u^t, ⟨t, rfl⟩, by simp [u]⟩
  · rintro ⟨v, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, by simp [u]⟩

/-- Forward repetition uses only the original circuit's literal placements. -/
def repeatCircuit {G : Library} {n : ℕ} (C : Circuit G n) : ℕ → Circuit G n
  | 0 => []
  | t+1 => repeatCircuit C t ++ C

theorem repeatCircuit_eval {G : Library} {n : ℕ} (C : Circuit G n) (t : ℕ) :
    (repeatCircuit C t).eval = C.eval ^ t := by
  induction t with
  | zero => simp [repeatCircuit]
  | succ t ih => rw [repeatCircuit, Circuit.eval_append, ih, pow_succ']

@[simp] theorem repeatCircuit_length {G : Library} {n : ℕ} (C : Circuit G n) (t : ℕ) :
    (repeatCircuit C t).length = t * C.length := by
  induction t with
  | zero => simp [repeatCircuit]
  | succ t ih => simp [repeatCircuit, ih, Nat.succ_mul]

/-- A circuit adjoint is approximated by forward repetition of that same circuit.
This is an existence statement, with no bound on repetition count. -/
theorem circuit_adjoint_mem_closure {G : Library} {n : ℕ} (C : Circuit G n) :
    C.eval.conjTranspose ∈ closure (Set.range (fun t => (repeatCircuit C t).eval)) := by
  simp only [repeatCircuit_eval]
  exact adjoint_mem_closure_powers C.eval
    (CircuitUnitarity.circuit_left_unitary C) (CircuitUnitarity.circuit_right_unitary C)

/-- Native placed-gate adjoints are limits of lists of the very same placed gate. -/
theorem placed_adjoint_mem_closure {G : Library} {n : ℕ} (p : PlacedGate G n) :
    p.matrix.conjTranspose ∈ closure (Set.range (fun t : ℕ => Circuit.eval (List.replicate t p))) := by
  have he : ∀ t : ℕ, Circuit.eval (List.replicate t p) = p.matrix ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => simp [List.replicate_succ, ih, pow_succ]
  simp only [he]
  exact adjoint_mem_closure_powers p.matrix
    (CircuitUnitarity.placed_left_unitary p) (CircuitUnitarity.placed_right_unitary p)

/-- Fixed computational-basis boundaries are preserved throughout approximation. -/
theorem circuit_adjoint_amplitude_mem_closure {G : Library} {n : ℕ}
    (C : Circuit G n) (x y : Bits n) :
    star (C.amplitude y x) ∈
      closure (Set.range (fun t => (repeatCircuit C t).amplitude x y)) := by
  have hc : Continuous (fun U : QMatrix n => U y x) := by fun_prop
  have h := mem_closure_image hc.continuousAt (circuit_adjoint_mem_closure C)
  simpa only [← Set.range_comp, Function.comp_def, Circuit.amplitude, Matrix.conjTranspose_apply] using h

/-- Arbitrarily small operator-norm error, without an efficiency assertion. -/
theorem circuit_adjoint_approximation {G : Library} {n : ℕ} (C : Circuit G n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℕ, dist C.eval.conjTranspose (repeatCircuit C t).eval < ε := by
  obtain ⟨V, ⟨t, rfl⟩, h⟩ := Metric.mem_closure_iff.mp (circuit_adjoint_mem_closure C) ε hε
  exact ⟨t, h⟩

/-- Even limits of realizable fixed-width circuits have adjoints in the same closure. -/
theorem physical_closure_adjoint {G : Library} {n : ℕ} {U : QMatrix n}
    (hU : U ∈ closure (Set.range (Circuit.eval (G := G) (n := n)))) :
    U.conjTranspose ∈ closure (Set.range (Circuit.eval (G := G) (n := n))) := by
  have hm : Set.MapsTo (fun V : QMatrix n => V.conjTranspose)
      (Set.range (Circuit.eval (G := G) (n := n)))
      (closure (Set.range (Circuit.eval (G := G) (n := n)))) := by
    rintro V ⟨C, rfl⟩
    apply closure_mono (t := Set.range (Circuit.eval (G := G) (n := n)))
      (fun W hW => ?_) (circuit_adjoint_mem_closure C)
    obtain ⟨t, rfl⟩ := hW
    exact ⟨repeatCircuit C t, rfl⟩
  exact hm.closure_left (by fun_prop) isClosed_closure hU

end AdjointClosure
end AmplitudeNorm
