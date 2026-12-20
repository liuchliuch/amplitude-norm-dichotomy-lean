import AmplitudeNorm.CompactRecoveryPhysicalSplit

/-! Actual lower-arity projections used by the stabilizer induction. A
plus effect is supplied as an actual preparation and reversed by the dagger
library; it is not inserted as an unlicensed basis change. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer CompactUnary CircuitTensor LiveWireNetwork
variable {n : ℕ}

theorem join_empty_right (x : Bits n) : join x (Fin.elim0 : Bits 0) = x := by
  simpa only [join, Function.comp_def, Fin.cast_refl, id_eq] using
    (Fin.append_right_nil x (Fin.elim0 : Bits 0) rfl)

def postselectLast {G : Library} (S : Gadget G 0 (n+1)) (E : Gadget G 1 0) :
    Gadget G 0 n :=
  GadgetComposition.compose S (GadgetTensor.tensor (GadgetNetwork.identity G n) E)

theorem postselectLast_matrix {G : Library} (S : Gadget G 0 (n+1))
    (E : Gadget G 1 0) (x : Bits n) :
    (postselectLast S E).matrix x Fin.elim0 =
      ∑ b : Bits 1, E.matrix Fin.elim0 b * S.matrix (join x b) Fin.elim0 := by
  rw [postselectLast, GadgetComposition.compose_matrix, Matrix.mul_apply, sum_bits_join]
  have he (y : Bits n) (b : Bits 1) :
      (GadgetTensor.tensor (GadgetNetwork.identity G n) E).matrix x (join y b) =
      (1 : QMatrix n) x y * E.matrix Fin.elim0 b := by
    simpa only [join_empty_right, GadgetNetwork.identity_matrix] using
      GadgetTensor.tensor_matrix_join (GadgetNetwork.identity G n) E y x b Fin.elim0
  simp only [he, Matrix.one_apply]
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  simp

/-- If the plus ray has an actual preparation, the sum of the two slices
has an actual lower-arity preparation, with its exact scalar retained. -/
theorem actual_plus_projection {G : Library}
    (S : Gadget (DaggerLibrary.library G) 0 (n+1))
    (R : Gadget (DaggerLibrary.library G) 0 1) (z : ℂ)
    (hR : ∀ b : Bits 1, R.matrix b Fin.elim0 = z) (x : Bits n) :
    (postselectLast S (DaggerLibrary.daggerGadget R)).matrix x Fin.elim0 =
      star z * (headSlice (rotateState (fun y => S.matrix y Fin.elim0)) false x +
        headSlice (rotateState (fun y => S.matrix y Fin.elim0)) true x) := by
  rw [postselectLast_matrix]
  simp only [DaggerLibrary.daggerGadget_matrix, Matrix.conjTranspose_apply, hR]
  rw [← Finset.mul_sum]
  congr 1
  rw [show (∑ b : Bits 1, S.matrix (join x b) Fin.elim0) =
      S.matrix (join x (fun _ => false)) Fin.elim0 +
      S.matrix (join x (fun _ => true)) Fin.elim0 by
        rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
        simp only [Fintype.sum_bool]
        have hu (b : Bool) : (uniqueElim b : Bits 1) = fun _ => b := by
          funext i
          fin_cases i
          rfl
        simp only [Equiv.funUnique, Equiv.piUnique, Equiv.coe_fn_mk, Equiv.symm_mk, hu, add_comm]]
  simp only [headSlice_rotateState, join, Fin.append_right_eq_snoc]

end AmplitudeNorm.CompactRecovery
