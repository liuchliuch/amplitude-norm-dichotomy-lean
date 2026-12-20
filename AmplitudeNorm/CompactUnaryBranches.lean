import AmplitudeNorm.CompactUnaryClosure
import AmplitudeNorm.LiveWireNetwork

/-! Actual one-bit postselection branches and their positive unary Gram gadgets.
The completeness sum is an equality between already constructed matrices, never
a sum constructor in the physical language. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Reverse a rectangular actual map and compose in the permitted direction. -/
def gramGadget {G : Library} {m n : ℕ} (T : Gadget (DaggerLibrary.library G) m n) :
    Gadget (DaggerLibrary.library G) m m :=
  GadgetComposition.compose T (DaggerLibrary.daggerGadget T)

@[simp] theorem gramGadget_matrix {G : Library} {m n : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n) :
    (gramGadget T).matrix = T.matrix.conjTranspose * T.matrix := by
  rw [gramGadget, GadgetComposition.compose_matrix, DaggerLibrary.daggerGadget_matrix]

theorem gramGadget_positive {G : Library} {m n : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n) : (gramGadget T).matrix.PosSemidef := by
  rw [gramGadget_matrix]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem gramGadget_scalar {G : Library} (hG : ¬ G.HasUnaryFilter) {n : ℕ}
    (T : Gadget (DaggerLibrary.library G) 1 n) (hd : (gramGadget T).matrix.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ T.matrix.conjTranspose * T.matrix = (c : ℂ) • 1 := by
  simpa only [gramGadget_matrix] using
    dagger_positive_scalar hG (gramGadget T) (gramGadget_positive T) hd

def succPorts (n : ℕ) : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩

def pinFirst {G : Library} {m n : ℕ} (T : Gadget G m (n + 1)) (b : Bool) :
    Gadget G m n where
  width := T.width
  circuit := T.circuit
  inputPorts := T.inputPorts
  outputPorts := (succPorts n).trans T.outputPorts
  initialBits := T.initialBits
  finalBits := fillPorts T.outputPorts T.finalBits (Fin.cons b (fun _ => false))

theorem fill_succPorts {n : ℕ} (b : Bool) (x y : Bits n) :
    fillPorts (succPorts n) (Fin.cons b x) y = Fin.cons b y := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [fillPorts_off_port]
    · rfl
    · rintro ⟨j, hj⟩
      exact Fin.succ_ne_zero j hj
  · exact fillPorts_on_port (succPorts n) _ y j

@[simp] theorem pinFirst_matrix {G : Library} {m n : ℕ}
    (T : Gadget G m (n + 1)) (b : Bool) (y : Bits n) (x : Bits m) :
    (pinFirst T b).matrix y x = T.matrix (Fin.cons b y) x := by
  change T.circuit.amplitude _
    (fillPorts ((succPorts n).trans T.outputPorts)
      (fillPorts T.outputPorts T.finalBits (Fin.cons b (fun _ => false))) y) = _
  rw [GadgetComposition.fill_nested, fill_succPorts]
  rfl

def consEquiv (n : ℕ) : (Bool × Bits n) ≃ Bits (n + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv p := by simp
  right_inv x := by ext i; exact Fin.cases rfl (fun _ => rfl) i

theorem sum_bits_cons {n : ℕ} (f : Bits (n + 1) → ℂ) :
    ∑ x, f x = (∑ x, f (Fin.cons false x)) + ∑ x, f (Fin.cons true x) := by
  rw [← (consEquiv n).sum_comp]
  simp only [Fintype.sum_prod_type, consEquiv, Equiv.coe_fn_mk, Fintype.sum_bool]
  exact add_comm _ _

/-- The two physical computational outcomes resolve the parent's Gram exactly. -/
theorem gram_pinFirst_complete {G : Library} {m n : ℕ}
    (T : Gadget (DaggerLibrary.library G) m (n + 1)) :
    (gramGadget (pinFirst T false)).matrix + (gramGadget (pinFirst T true)).matrix =
      (gramGadget T).matrix := by
  simp only [gramGadget_matrix]
  ext y x
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, pinFirst_matrix]
  exact (sum_bits_cons (fun z => star (T.matrix z y) * T.matrix z x)).symm

/-- Any nonzero rectangular branch gives a nonzero actual positive unary. -/
theorem gramGadget_ne_zero {G : Library} {m n : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n) (hT : T.matrix ≠ 0) :
    (gramGadget T).matrix ≠ 0 := by
  rw [gramGadget_matrix]
  exact mt Matrix.conjTranspose_mul_self_eq_zero.mp hT

/-- Completeness in either order, including the opposite chosen outcome. -/
theorem gram_pinFirst_complete_at {G : Library} {m n : ℕ}
    (T : Gadget (DaggerLibrary.library G) m (n + 1)) (b : Bool) :
    (gramGadget (pinFirst T b)).matrix + (gramGadget (pinFirst T (!b))).matrix =
      (gramGadget T).matrix := by
  cases b
  · exact gram_pinFirst_complete T
  · simpa only [Bool.not_true, add_comm] using gram_pinFirst_complete T

end AmplitudeNorm.CompactUnary
