import AmplitudeNorm.CompactRecoveryFrameDagger

/-! Exact two-way transport of actual state rays through the semantic
algebraic diagonal-coordinate library, including adjoint completion. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer
variable {n : ℕ}

def frameVector (D : DiagonalUnaryFrame) (v : Bits n → ℂ) : Bits n → ℂ :=
  fun x => star (D.tensorEntry x) * v x

def framePlaced {G : Library} {D : AlgebraicDiagonalFrame}
    (p : PlacedGate G n) : PlacedGate (frameLibrary G D) n := ⟨p.gate,p.wires⟩

def frameGadget {G : Library} (D : AlgebraicDiagonalFrame) {m n : ℕ}
    (S : Gadget G m n) : Gadget (frameLibrary G D) m n where
  width := S.width
  circuit := S.circuit.map framePlaced
  inputPorts := S.inputPorts
  outputPorts := S.outputPorts
  initialBits := S.initialBits
  finalBits := S.finalBits

theorem unframe_frameGadget {G : Library} (D : AlgebraicDiagonalFrame) {m n : ℕ}
    (S : Gadget G m n) : unframeGadget (frameGadget D S) = S := by
  have hf : (unframePlaced (G := G) (D := D) ∘ framePlaced) =
      (id : PlacedGate G S.width → PlacedGate G S.width) := by
    funext p
    cases p
    rfl
  cases S
  simp only [frameGadget, unframeGadget, unframeCircuit, List.map_map, hf, List.map_id_fun, id_eq]

theorem frameGadget_state_vector {G : Library} (D : AlgebraicDiagonalFrame)
    (S : Gadget G 0 n) :
    (fun x => (frameGadget D S).matrix x Fin.elim0) =
      privateFramePhase D.frame (frameGadget D S) • frameVector D.frame (fun x => S.matrix x Fin.elim0) := by
  funext x
  rw [unframeGadget_matrix, unframe_frameGadget]
  simp [frameVector, DiagonalUnaryFrame.tensorEntry]

theorem unframeDagger_state_vector {G : Library} (D : AlgebraicDiagonalFrame)
    (S : Gadget (DaggerLibrary.library (frameLibrary G D)) 0 n) :
    ∃ c : ℂ, c ≠ 0 ∧ (fun x => S.matrix x Fin.elim0) =
      c • frameVector D.frame (fun x => (unframeDaggerGadget S).matrix x Fin.elim0) := by
  obtain ⟨c,hc,he⟩ := unframeDaggerGadget_matrix S
  refine ⟨c,hc,?_⟩
  funext x
  rw [he]
  simp [frameVector, DiagonalUnaryFrame.tensorEntry]

/-- Unary Pauli axes can be supplied entirely as semantic coordinates of
original actual dagger gadgets. -/
def FramedUnaryPauliAxes (G : Library) (D : DiagonalUnaryFrame) : Prop :=
  ∀ (S : Gadget (DaggerLibrary.library G) 0 1) (c : ℂ),
    IsNormalized (c • frameVector D (fun x => S.matrix x Fin.elim0)) →
    ∃ P : QMatrix 1, IsPauli P ∧ P.conjTranspose = P ∧ P ≠ 1 ∧
      P.mulVec (c • frameVector D (fun x => S.matrix x Fin.elim0)) =
        c • frameVector D (fun x => S.matrix x Fin.elim0)

theorem frameLibrary_unary_axes {G : Library} (D : AlgebraicDiagonalFrame)
    (haxes : FramedUnaryPauliAxes G D.frame) : UnaryPauliAxes (frameLibrary G D) := by
  intro S d hn
  obtain ⟨c,hc,he⟩ := unframeDagger_state_vector D S
  have he' : (d • fun x => S.matrix x Fin.elim0) =
      (d*c) • frameVector D.frame (fun x => (unframeDaggerGadget S).matrix x Fin.elim0) := by
    rw [he, smul_smul]
  rw [he'] at hn ⊢
  exact haxes (unframeDaggerGadget S) (d*c) hn

/-- A plus ray in semantic coordinates is a real gadget of the coordinate
library, preserving the exact nonzero scalar from private boundary pins. -/
theorem frameLibrary_plus_ray {G : Library} (D : AlgebraicDiagonalFrame)
    (R : Gadget (DaggerLibrary.library G) 0 1) (z : ℂ) (hz : z ≠ 0)
    (hR : ∀ b : Bits 1, frameVector D.frame (fun x => R.matrix x Fin.elim0) b = z) :
    ∃ (S : Gadget (DaggerLibrary.library (frameLibrary G D)) 0 1) (w : ℂ),
      w ≠ 0 ∧ ∀ b : Bits 1, S.matrix b Fin.elim0 = w := by
  let T := frameGadget D R
  let S := castGadget (frameLibrary_dagger G D).symm T
  refine ⟨S, privateFramePhase D.frame T * z,
    mul_ne_zero (privateFramePhase_ne_zero D.frame T) hz, ?_⟩
  intro b
  have he := congrFun (frameGadget_state_vector D R) b
  simpa only [S, castGadget_matrix, Pi.smul_apply, smul_eq_mul, hR] using he

end AmplitudeNorm.CompactRecovery
