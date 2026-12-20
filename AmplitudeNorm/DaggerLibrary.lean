import AmplitudeNorm.SignedCircuitClosure
import AmplitudeNorm.GadgetBoundaries
import AmplitudeNorm.FixedAlgebraicApproximation

/-! Adjoint completion is an auxiliary finite library, not an implicit extension
of allowed forward gates. Every auxiliary gadget is proved to lie in the
same-width, same-boundary forward closure before transferring structural facts. -/
noncomputable section
namespace AmplitudeNorm.DaggerLibrary
open CircuitUnitarity SignedCircuitClosure

abbrev Index (G : Library) := Fin G.gateCount × Bool

def decode (G : Library) : Fin (Fintype.card (Index G)) ≃ Index G :=
  (Fintype.equivFin (Index G)).symm

def matrix (G : Library) (i : Index G) : QMatrix (G.arity i.1) :=
  if i.2 then (G.matrix i.1).conjTranspose else G.matrix i.1

def library (G : Library) : Library where
  gateCount := Fintype.card (Index G)
  arity i := G.arity (decode G i).1
  matrix i := matrix G (decode G i)
  algebraic i y x := by
    unfold matrix
    split
    · exact (G.algebraic _ x y).algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
    · exact G.algebraic _ _ _
  left_unitary i := by
    unfold matrix
    split
    · simpa using G.right_unitary (decode G i).1
    · exact G.left_unitary _
  right_unitary i := by
    unfold matrix
    split
    · simpa using G.left_unitary (decode G i).1
    · exact G.right_unitary _

def placedAt {G : Library} {n : ℕ}
    (k : Fin (Fintype.card (Index G))) (i : Index G) (h : decode G k = i)
    (wires : Fin (G.arity i.1) ↪ Fin n) : PlacedGate (library G) n where
  gate := k
  wires := by
    change Fin (G.arity (decode G k).1) ↪ Fin n
    exact h.symm ▸ wires

theorem placedAt_matrix {G : Library} {n : ℕ}
    (k : Fin (Fintype.card (Index G))) (i : Index G) (h : decode G k = i)
    (wires : Fin (G.arity i.1) ↪ Fin n) :
    (placedAt k i h wires).matrix = liftMatrix wires (matrix G i) := by
  cases h
  rw [placed_eq_lift]
  rfl

/-- A named original gate or its formal adjoint, with unchanged ordered ports. -/
def placed {G : Library} {n : ℕ} (p : PlacedGate G n) (d : Bool) :
    PlacedGate (library G) n :=
  placedAt ((decode G).symm (p.gate, d)) (p.gate,d)
    ((decode G).apply_symm_apply _) p.wires

theorem placed_matrix {G : Library} {n : ℕ} (p : PlacedGate G n) (d : Bool) :
    (placed p d).matrix = if d then p.matrix.conjTranspose else p.matrix := by
  rw [placed, placedAt_matrix, placed_eq_lift]
  cases d
  · rfl
  · exact CircuitUnitarity.lift_star p.wires (G.matrix p.gate)

/-- Forget the dagger flag but preserve the literal ordered placement. -/
def unsigned {G : Library} {n : ℕ} (p : PlacedGate (library G) n) : PlacedGate G n :=
  ⟨(decode G p.gate).1, p.wires⟩

def signed {G : Library} {n : ℕ} (p : PlacedGate (library G) n) : SignedGate G n :=
  ⟨unsigned p, (decode G p.gate).2⟩

theorem signed_matrix {G : Library} {n : ℕ} (p : PlacedGate (library G) n) :
    (signed p).matrix = p.matrix := by
  rw [placed_eq_lift]
  change (if (decode G p.gate).2 then (unsigned p).matrix.conjTranspose else
    (unsigned p).matrix) = liftMatrix p.wires (matrix G (decode G p.gate))
  rw [placed_eq_lift]
  unfold matrix
  split
  · exact (CircuitUnitarity.lift_star p.wires _).symm
  · rfl

theorem signed_eval {G : Library} {n : ℕ} (C : Circuit (library G) n) :
    SignedCircuitClosure.eval (C.map signed) = C.eval := by
  induction C with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, SignedCircuitClosure.eval, Circuit.eval_cons,
      ih, signed_matrix]

def signedGadget {G : Library} {m n : ℕ} (T : Gadget (library G) m n) : SignedGadget G m n where
  width := T.width
  circuit := T.circuit.map signed
  inputPorts := T.inputPorts
  outputPorts := T.outputPorts
  initialBits := T.initialBits
  finalBits := T.finalBits

theorem signedGadget_matrix {G : Library} {m n : ℕ} (T : Gadget (library G) m n) :
    (signedGadget T).matrix = T.matrix := by
  change restrict T.inputPorts T.outputPorts T.initialBits T.finalBits
    (SignedCircuitClosure.eval (T.circuit.map signed)) = T.matrix
  rw [signed_eval]
  rfl

theorem gadget_mem_forward_closure {G : Library} {m n : ℕ} (T : Gadget (library G) m n) :
    T.matrix ∈ closure (Set.range (fun C : Circuit G T.width =>
      ((signedGadget T).realize C).matrix)) := by
  rw [← signedGadget_matrix T]
  exact signedGadget_mem_closure (signedGadget T)

/-- Absence of coherence is a closed, basis-coordinate condition. -/
theorem no_coherence {G : Library} (hG : ¬ G.HasForwardCoherence) :
    ¬ (library G).HasForwardCoherence := by
  rintro ⟨T, h0, h1⟩
  let S : Set (Matrix (Bits 1) (Bits 0) ℂ) :=
    {M | M (fun _ => false) Fin.elim0 = 0 ∨ M (fun _ => true) Fin.elim0 = 0}
  have hclosed : IsClosed S := by
    apply IsClosed.union
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  have hsub : Set.range (fun C : Circuit G T.width =>
      ((signedGadget T).realize C).matrix) ⊆ S := by
    rintro _ ⟨C,rfl⟩
    by_contra h
    change ¬ (_ = 0 ∨ _ = 0) at h
    push Not at h
    exact hG ⟨(signedGadget T).realize C,h⟩
  have ht := (closure_minimal hsub hclosed) (gadget_mem_forward_closure T)
  exact ht.elim h0 h1

/-- Literal adjoint reversal is available inside the auxiliary library only. -/
def flipPlaced {G : Library} {n : ℕ} (p : PlacedGate (library G) n) :
    PlacedGate (library G) n := placed (unsigned p) (!(decode G p.gate).2)

theorem flipPlaced_matrix {G : Library} {n : ℕ} (p : PlacedGate (library G) n) :
    (flipPlaced p).matrix = p.matrix.conjTranspose := by
  rw [flipPlaced, placed_matrix, ← signed_matrix p]
  change (if !(decode G p.gate).2 then (unsigned p).matrix.conjTranspose else (unsigned p).matrix) =
    (if (decode G p.gate).2 then (unsigned p).matrix.conjTranspose else (unsigned p).matrix).conjTranspose
  cases (decode G p.gate).2 <;> simp

def daggerCircuit {G : Library} {n : ℕ} : Circuit (library G) n → Circuit (library G) n
  | [] => []
  | p :: ps => daggerCircuit ps ++ [flipPlaced p]

theorem daggerCircuit_eval {G : Library} {n : ℕ} (C : Circuit (library G) n) :
    (daggerCircuit C).eval = C.eval.conjTranspose := by
  induction C with
  | nil => simp [daggerCircuit]
  | cons p ps ih =>
    simp only [daggerCircuit, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil,
      Matrix.one_mul, flipPlaced_matrix, ih, Matrix.conjTranspose_mul]

theorem daggerCircuit_length {G : Library} {n : ℕ} (C : Circuit (library G) n) :
    (daggerCircuit C).length = C.length := by
  induction C with
  | nil => rfl
  | cons p ps ih => simp [daggerCircuit, ih]

def embedCircuit {G : Library} {n : ℕ} (C : Circuit G n) : Circuit (library G) n :=
  C.map (fun p => placed p false)

theorem embedCircuit_eval {G : Library} {n : ℕ} (C : Circuit G n) :
    (embedCircuit C).eval = C.eval := by
  induction C with
  | nil => rfl
  | cons p ps ih =>
    change (embedCircuit ps).eval * (placed p false).matrix = Circuit.eval ps * p.matrix
    rw [ih, placed_matrix]
    rfl

def embedGadget {G : Library} {m n : ℕ} (T : Gadget G m n) : Gadget (library G) m n where
  width := T.width
  circuit := embedCircuit T.circuit
  inputPorts := T.inputPorts
  outputPorts := T.outputPorts
  initialBits := T.initialBits
  finalBits := T.finalBits

theorem embedGadget_matrix {G : Library} {m n : ℕ} (T : Gadget G m n) :
    (embedGadget T).matrix = T.matrix := by
  change (fun y x => (embedCircuit T.circuit).eval
    (fillPorts T.outputPorts T.finalBits y) (fillPorts T.inputPorts T.initialBits x)) = T.matrix
  rw [embedCircuit_eval]
  rfl

def daggerGadget {G : Library} {m n : ℕ} (T : Gadget (library G) m n) : Gadget (library G) n m where
  width := T.width
  circuit := daggerCircuit T.circuit
  inputPorts := T.outputPorts
  outputPorts := T.inputPorts
  initialBits := T.finalBits
  finalBits := T.initialBits

theorem daggerGadget_matrix {G : Library} {m n : ℕ} (T : Gadget (library G) m n) :
    (daggerGadget T).matrix = T.matrix.conjTranspose := by
  change (fun y x => (daggerCircuit T.circuit).eval
    (fillPorts T.inputPorts T.initialBits y) (fillPorts T.outputPorts T.finalBits x)) = T.matrix.conjTranspose
  rw [daggerCircuit_eval]
  rfl

end AmplitudeNorm.DaggerLibrary
