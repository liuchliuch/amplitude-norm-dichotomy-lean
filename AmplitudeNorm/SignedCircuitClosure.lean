import AmplitudeNorm.AdjointClosure

namespace AmplitudeNorm
namespace SignedCircuitClosure

/-- Formal inverse gates are used only on the target side of the approximation. -/
structure SignedGate (G : Library) (n : ℕ) where
  placed : PlacedGate G n
  dagger : Bool

noncomputable def SignedGate.matrix {G : Library} {n : ℕ} (p : SignedGate G n) : QMatrix n :=
  if p.dagger then p.placed.matrix.conjTranspose else p.placed.matrix

abbrev SignedCircuit (G : Library) (n : ℕ) := List (SignedGate G n)

noncomputable def eval {G : Library} {n : ℕ} : SignedCircuit G n → QMatrix n
  | [] => 1
  | p :: ps => eval ps * p.matrix

/-- The submonoid consists of literal forward circuits, not formal signed words. -/
def physicalMonoid (G : Library) (n : ℕ) : Submonoid (QMatrix n) where
  carrier := Set.range (Circuit.eval (G := G) (n := n))
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro U V ⟨C, rfl⟩ ⟨D, rfl⟩
    exact ⟨D ++ C, Circuit.eval_append D C⟩

theorem signedGate_mem_closure {G : Library} {n : ℕ} (p : SignedGate G n) :
    p.matrix ∈ closure (Set.range (Circuit.eval (G := G) (n := n))) := by
  have h : p.placed.matrix ∈ closure (Set.range (Circuit.eval (G := G) (n := n))) := by
    apply subset_closure
    exact ⟨[p.placed], by simp⟩
  unfold SignedGate.matrix
  split
  · exact AdjointClosure.physical_closure_adjoint h
  · exact h

/-- Every finite native-and-adjoint word is a limit of actual forward circuits. -/
theorem signedCircuit_mem_closure {G : Library} {n : ℕ} (C : SignedCircuit G n) :
    eval C ∈ closure (Set.range (Circuit.eval (G := G) (n := n))) := by
  change eval C ∈ (physicalMonoid G n).topologicalClosure
  induction C with
  | nil => exact (physicalMonoid G n).topologicalClosure.one_mem
  | cons p ps ih =>
    exact (physicalMonoid G n).topologicalClosure.mul_mem ih (signedGate_mem_closure p)

/-- Fixed boundary restriction, allowing arbitrary private width. -/
noncomputable def restrict {w m n : ℕ} (ip : Fin m ↪ Fin w) (op : Fin n ↪ Fin w)
    (initial final : Bits w) (U : QMatrix w) : Matrix (Bits n) (Bits m) ℂ :=
  fun y x => U (fillPorts op final y) (fillPorts ip initial x)

theorem continuous_restrict {w m n : ℕ} (ip : Fin m ↪ Fin w) (op : Fin n ↪ Fin w)
    (initial final : Bits w) : Continuous (restrict ip op initial final) := by
  unfold restrict
  fun_prop

/-- A signed gadget retains its exact width, ordered ports and boundary bitstrings. -/
structure SignedGadget (G : Library) (m n : ℕ) where
  width : ℕ
  circuit : SignedCircuit G width
  inputPorts : Fin m ↪ Fin width
  outputPorts : Fin n ↪ Fin width
  initialBits : Bits width
  finalBits : Bits width

noncomputable def SignedGadget.matrix {G : Library} {m n : ℕ} (T : SignedGadget G m n) :
    Matrix (Bits n) (Bits m) ℂ :=
  restrict T.inputPorts T.outputPorts T.initialBits T.finalBits (eval T.circuit)

/-- Only the gate list varies in this family of genuinely physical gadgets. -/
def SignedGadget.realize {G : Library} {m n : ℕ} (T : SignedGadget G m n)
    (C : Circuit G T.width) : Gadget G m n where
  width := T.width
  circuit := C
  inputPorts := T.inputPorts
  outputPorts := T.outputPorts
  initialBits := T.initialBits
  finalBits := T.finalBits

/-- Adjoint completion for rectangular postselected maps, with all boundaries fixed.
This is approximation in ordinary matrix topology, not projective equivalence. -/
theorem signedGadget_mem_closure {G : Library} {m n : ℕ} (T : SignedGadget G m n) :
    T.matrix ∈ closure (Set.range (fun C : Circuit G T.width => (T.realize C).matrix)) := by
  have h := mem_closure_image
    (continuous_restrict T.inputPorts T.outputPorts T.initialBits T.finalBits).continuousAt
    (signedCircuit_mem_closure T.circuit)
  change restrict T.inputPorts T.outputPorts T.initialBits T.finalBits (eval T.circuit) ∈
    closure (Set.range (fun C : Circuit G T.width =>
      restrict T.inputPorts T.outputPorts T.initialBits T.finalBits C.eval))
  simpa only [← Set.range_comp, Function.comp_def] using h

open scoped Matrix.Norms.Elementwise in
/-- Simultaneous rectangular-matrix approximation by a single forward gadget. -/
theorem signedGadget_approximation {G : Library} {m n : ℕ} (T : SignedGadget G m n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Circuit G T.width, dist T.matrix (T.realize C).matrix < ε := by
  obtain ⟨V, ⟨C, rfl⟩, h⟩ := Metric.mem_closure_iff.mp (signedGadget_mem_closure T) ε hε
  exact ⟨C, h⟩

/-- Fixed boundary data are unchanged, definitionally, by physical realization. -/
theorem realize_boundary_data {G : Library} {m n : ℕ} (T : SignedGadget G m n)
    (C : Circuit G T.width) :
    (T.realize C).width = T.width ∧
    (T.realize C).inputPorts = T.inputPorts ∧
    (T.realize C).outputPorts = T.outputPorts ∧
    (T.realize C).initialBits = T.initialBits ∧
    (T.realize C).finalBits = T.finalBits := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end SignedCircuitClosure
end AmplitudeNorm
