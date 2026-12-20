import AmplitudeNorm.CompactRecoveryFrameNoFilter

/-! Diagonal coordinates commute with formal adjoint completion. This is
an equality of semantic finite libraries, not a physical frame gate. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CliffordFrameAlgebraic

theorem frameLibrary_dagger (G : Library) (D : AlgebraicDiagonalFrame) :
    DaggerLibrary.library (frameLibrary G D) = frameLibrary (DaggerLibrary.library G) D := by
  unfold DaggerLibrary.library frameLibrary
  congr 1
  funext i
  change DaggerLibrary.matrix (frameLibrary G D) (DaggerLibrary.decode G i) =
    D.frame.conjugate (DaggerLibrary.matrix G (DaggerLibrary.decode G i))
  unfold DaggerLibrary.matrix
  split
  · exact (conjugate_star D.frame _).symm
  · rfl

def castGadget {G H : Library} (h : G = H) {m n : ℕ} (S : Gadget G m n) : Gadget H m n := h ▸ S

@[simp] theorem castGadget_matrix {G H : Library} (h : G = H) {m n : ℕ} (S : Gadget G m n) :
    (castGadget h S).matrix = S.matrix := by
  cases h
  rfl

/-- Forget only the semantic coordinate relabeling of the same dagger
syntax, retaining its original physical circuit. -/
def unframeDaggerGadget {G : Library} {D : AlgebraicDiagonalFrame} {m n : ℕ}
    (S : Gadget (DaggerLibrary.library (frameLibrary G D)) m n) :
    Gadget (DaggerLibrary.library G) m n :=
  unframeGadget (castGadget (frameLibrary_dagger G D) S)

theorem unframeDaggerGadget_matrix {G : Library} {D : AlgebraicDiagonalFrame} {m n : ℕ}
    (S : Gadget (DaggerLibrary.library (frameLibrary G D)) m n) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y x, S.matrix y x = c *
      (star (D.frame.tensorEntry y) * (unframeDaggerGadget S).matrix y x * D.frame.tensorEntry x) := by
  let T := castGadget (frameLibrary_dagger G D) S
  refine ⟨privateFramePhase D.frame T, privateFramePhase_ne_zero D.frame T, ?_⟩
  intro y x
  have h := unframeGadget_matrix T y x
  simpa only [T, castGadget_matrix, unframeDaggerGadget] using h

end AmplitudeNorm.CompactRecovery
