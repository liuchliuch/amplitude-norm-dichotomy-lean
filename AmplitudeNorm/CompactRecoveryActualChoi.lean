import AmplitudeNorm.CompactRecoveryChoiClifford
import AmplitudeNorm.DiagonalFrame

/-! Physical application to one block of an actual cup, and cancellation
of its unitary twist after both Choi states have been classified. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer CompactUnary CircuitTensor GadgetTensor
variable {n : ℕ}

def applyChoiLeft {G : Library} (C : Gadget G 0 (n+n)) (T : Gadget G n n) :
    Gadget G 0 (n+n) :=
  GadgetComposition.compose C (GadgetTensor.tensor T (GadgetNetwork.identity G n))

theorem applyChoiLeft_vector {G : Library} (C : Gadget G 0 (n+n)) (T : Gadget G n n)
    (W : QMatrix n) (c : ℂ)
    (hC : (fun x => C.matrix x Fin.elim0) = c • choiVector W) :
    (fun x => (applyChoiLeft C T).matrix x Fin.elim0) = c • choiVector (T.matrix * W) := by
  funext x
  rw [applyChoiLeft, GadgetComposition.compose_matrix]
  change (GadgetTensor.tensor T (GadgetNetwork.identity G n)).matrix.mulVec
    (fun y => C.matrix y Fin.elim0) x = _
  rw [hC, GadgetTensor.tensor_matrix, GadgetNetwork.identity_matrix, Matrix.mulVec_smul,
    tensor_choi_action, Matrix.transpose_one, Matrix.mul_one]

theorem unitary_choi_ne_zero (W : QMatrix n) (hW : W.conjTranspose*W = 1) :
    choiVector W ≠ 0 := by
  intro h
  have hz : W = 0 := by
    apply choiVector_injective
    exact h.trans (by funext x; rfl)
  have he := congrArg (fun M : QMatrix n => M (fun _ => false) (fun _ => false)) hW
  simp [hz] at he

/-- Any actual unitary Choi ray is Clifford once actual states have been
classified. Normalization is derived mathematically, not supplied as a gate. -/
theorem clifford_of_actual_choi {G : Library}
    (hst : ∀ (S : Gadget G 0 (n+n)) (d : ℂ),
      IsNormalized (d • fun x => S.matrix x Fin.elim0) →
      IsStabilizerState (d • fun x => S.matrix x Fin.elim0))
    (C : Gadget G 0 (n+n)) (W : QMatrix n) (c : ℂ) (hc : c ≠ 0)
    (hWl : W.conjTranspose*W = 1) (hWr : W*W.conjTranspose = 1)
    (hC : (fun x => C.matrix x Fin.elim0) = c • choiVector W) : IsClifford W := by
  have hv : (fun x => C.matrix x Fin.elim0) ≠ 0 := by
    rw [hC]
    exact smul_ne_zero hc (unitary_choi_ne_zero W hWl)
  obtain ⟨d,hd,hn⟩ := exists_normalized_scale _ hv
  have hs := hst C d hn
  rw [hC, smul_smul] at hs
  exact clifford_of_stabilizer_choi W hWl hWr (d*c) (mul_ne_zero hd hc) hs

/-- An actual maximally entangled cup may have any unitary twist W.
Applying T to its first block is physical; both W and T W become Clifford
from actual state classification, so the twist cancels semantically. -/
theorem clifford_of_actual_unitary_cup {G : Library}
    (hst : ∀ (S : Gadget G 0 (n+n)) (d : ℂ),
      IsNormalized (d • fun x => S.matrix x Fin.elim0) →
      IsStabilizerState (d • fun x => S.matrix x Fin.elim0))
    (C : Gadget G 0 (n+n)) (W : QMatrix n) (c : ℂ) (hc : c ≠ 0)
    (hWl : W.conjTranspose*W = 1) (hWr : W*W.conjTranspose = 1)
    (hC : (fun x => C.matrix x Fin.elim0) = c • choiVector W)
    (T : Gadget G n n) (hTl : T.matrix.conjTranspose*T.matrix = 1)
    (hTr : T.matrix*T.matrix.conjTranspose = 1) : IsClifford T.matrix := by
  have hW := clifford_of_actual_choi hst C W c hc hWl hWr hC
  have hl : (T.matrix*W).conjTranspose*(T.matrix*W) = 1 := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = W.conjTranspose*(T.matrix.conjTranspose*T.matrix)*W := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hTl, Matrix.mul_one, hWl]
  have hr : (T.matrix*W)*(T.matrix*W).conjTranspose = 1 := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = T.matrix*(W*W.conjTranspose)*T.matrix.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWr, Matrix.mul_one, hTr]
  have hTW := clifford_of_actual_choi hst (applyChoiLeft C T) (T.matrix*W) c hc hl hr
    (applyChoiLeft_vector C T W c hC)
  have hWi : IsClifford W.conjTranspose := by
    simpa only [IsClifford, Matrix.conjTranspose_conjTranspose] using And.symm hW
  have hh := hTW.mul hWi
  simpa only [Matrix.mul_assoc, hWr, Matrix.mul_one] using hh

end AmplitudeNorm.CompactRecovery
