import AmplitudeNorm.CoherentControlRecoveryTwoRays
import AmplitudeNorm.GadgetBoundaries
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! Computational-projector rigidity. This is a matrix classification proof;
physical transport to all ordered positions is a separate obligation. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery

/-- Computational true projector on one wire. -/
def bitProjector {n : ℕ} (i : Fin n) : QMatrix n :=
  Matrix.diagonal (fun x => if x i then 1 else 0)

/-- A unitary whose transported computational projectors are all diagonal is
monomial. This uses individual matrix entries, not spectral eigenspace axioms. -/
theorem monomial_of_transported_projectors_diagonal {n : ℕ}
    (U : QMatrix n) (hU : U * U.conjTranspose = 1)
    (hd : ∀ i : Fin n, (U.conjTranspose * bitProjector i * U).IsDiag) :
    IsMonomial U := by
  have hdet : U.det ≠ 0 := by
    have he := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_one] at he
    intro hz
    rw [hz,zero_mul] at he
    exact zero_ne_one he
  apply monomial_of_column_sparse U hdet
  intro x y z hy hz
  funext i
  let D := U.conjTranspose * bitProjector i * U
  have htransport : bitProjector i * U = U * D := by
    dsimp only [D]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hentry (w : Bits n) :
      (if w i then (1 : ℂ) else 0) * U w x = U w x * D x x := by
    have he := congrArg (fun M : QMatrix n => M w x) htransport
    have hD : Matrix.diagonal (Matrix.diag D) = D := (hd i).diagonal_diag
    rw [← hD] at he
    simpa only [bitProjector, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.diag_apply] using he
  have hy' : (if y i then (1 : ℂ) else 0) = D x x := by
    apply mul_left_cancel₀ hy
    rw [mul_comm (U y x)]
    exact hentry y
  have hz' : (if z i then (1 : ℂ) else 0) = D x x := by
    apply mul_left_cancel₀ hz
    rw [mul_comm (U z x)]
    exact hentry z
  have he := hy'.trans hz'.symm
  have hinj : Function.Injective (fun b : Bool => if b then (1 : ℂ) else 0) := by
    intro a b
    cases a <;> cases b <;> simp
  exact hinj he

end AmplitudeNorm.CoherentControlRecovery
