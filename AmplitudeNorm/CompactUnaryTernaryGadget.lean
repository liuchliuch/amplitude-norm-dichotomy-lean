import AmplitudeNorm.CompactUnaryActualPair

/-! Actual one-input/two-output contractions and attaching an actual pair.
All maps are compiled from tensor, composition and boundary renaming. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open CircuitTensor CompactBoundary

/-- Arbitrary retained boundary size, including one live input. -/
def splitBoundaryEquiv {n r k : ℕ} (order : Fin (r+k) ≃ Fin n) :
    Bits r × Bits k ≃ Bits n where
  toFun p := join p.1 p.2 ∘ order.symm
  invFun y := (y ∘ order ∘ left r k, y ∘ order ∘ right r k)
  left_inv p := by
    apply Prod.ext <;> funext i <;> simp [Function.comp_def, join, left, right]
  right_inv y := by
    funext i
    change join ((y ∘ order) ∘ left r k) ((y ∘ order) ∘ right r k) (order.symm i) = y i
    rw [join_split]
    simp

/-- Prepare the pinned input factors while bypassing one live input. -/
def prepareInputs {G : Library} {m p : ℕ}
    (P : Fin p → Gadget G 0 1) (order : Fin (p+1) ≃ Fin m) : Gadget G 1 m :=
  LiveWireNetwork.rewire (GadgetTensor.tensor (productState p P) (GadgetNetwork.identity G 1))
    (Equiv.refl _) order

theorem prepareInputs_matrix {G : Library} {m p : ℕ}
    (P : Fin p → Gadget G 0 1) (order : Fin (p+1) ≃ Fin m) (y : Bits m) (b : Bits 1) :
    (prepareInputs P order).matrix y b =
      (∏ i, (P i).matrix (fun _ => y (order (left p 1 i))) Fin.elim0) *
        (1 : QMatrix 1) (y ∘ order ∘ right p 1) b := by
  rw [prepareInputs, LiveWireNetwork.rewire_matrix, GadgetTensor.tensor_matrix,
    GadgetNetwork.identity_matrix]
  change (productState p P).matrix _ _ * (1 : QMatrix 1) _ _ = _
  rw [productState_matrix]
  have hb : (b ∘ (Equiv.refl (Fin (0+1)))) ∘ right 0 1 = b := by
    funext i
    apply congrArg b
    apply Fin.ext
    simp [right]
  rw [hb]
  rfl

/-- Contract every original input but the selected live input. -/
def inputContract {G : Library} {m n p : ℕ} (T : Gadget G m n)
    (P : Fin p → Gadget G 0 1) (order : Fin (p+1) ≃ Fin m) : Gadget G 1 n :=
  GadgetComposition.compose (prepareInputs P order) T

theorem inputContract_matrix {G : Library} {m n p : ℕ} (T : Gadget G m n)
    (P : Fin p → Gadget G 0 1) (order : Fin (p+1) ≃ Fin m) (y : Bits n) (b : Bits 1) :
    (inputContract T P order).matrix y b =
      ∑ a : Bits p, T.matrix (y) (join a b ∘ order.symm) *
        ∏ i, (P i).matrix (fun _ => a i) Fin.elim0 := by
  classical
  rw [inputContract, GadgetComposition.compose_matrix, Matrix.mul_apply,
    ← Equiv.sum_comp (splitBoundaryEquiv order)]
  simp only [Fintype.sum_prod_type, prepareInputs_matrix, splitBoundaryEquiv,
    Equiv.coe_fn_mk, Function.comp_def, Equiv.symm_apply_apply]
  simp only [join, left, Function.Embedding.coeFn_mk, Fin.append_left]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Matrix.one_apply, Function.comp_def, Equiv.symm_apply_apply,
    join, right, Function.Embedding.coeFn_mk, Fin.append_right]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c hc hcb
    simp [hcb]
  · simp

/-- Pin all but two outputs, preserving one open input. -/
def ternaryContract {G : Library} {m n p r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n)
    (P : Fin p → Gadget (DaggerLibrary.library G) 0 1)
    (Q : Fin r → Gadget (DaggerLibrary.library G) 0 1)
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n) :
    Gadget (DaggerLibrary.library G) 1 2 :=
  GadgetComposition.compose (inputContract T P inputOrder)
    (LiveWireNetwork.rewire
      (GadgetTensor.tensor (productEffect r Q) (GadgetNetwork.identity _ 2))
      outputOrder (Equiv.refl _))

/-- Exact open-input tensor coefficients with all pinned boundaries explicit. -/
theorem ternaryContract_matrix {G : Library} {m n p r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n)
    (P : Fin p → Gadget (DaggerLibrary.library G) 0 1)
    (Q : Fin r → Gadget (DaggerLibrary.library G) 0 1)
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n)
    (y : Bits 2) (b : Bits 1) :
    (ternaryContract T P Q inputOrder outputOrder).matrix y b =
      ∑ a : Bits r, ∑ x : Bits p,
        T.matrix (join a y ∘ outputOrder.symm) (join x b ∘ inputOrder.symm) *
          (∏ i, star ((Q i).matrix (fun _ => a i) Fin.elim0)) *
          ∏ i, (P i).matrix (fun _ => x i) Fin.elim0 := by
  classical
  rw [ternaryContract, GadgetComposition.compose_matrix, Matrix.mul_apply,
    ← Equiv.sum_comp (splitBoundaryEquiv outputOrder)]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [LiveWireNetwork.rewire_matrix, GadgetTensor.tensor_matrix,
    GadgetNetwork.identity_matrix, GadgetTensor.matrixTensor, productEffect_matrix, splitBoundaryEquiv,
    Equiv.coe_fn_mk, Function.comp_def, Equiv.symm_apply_apply]
  simp only [join, left, Function.Embedding.coeFn_mk, Fin.append_left]
  simp only [Matrix.one_apply, join, right,
    Function.Embedding.coeFn_mk, Fin.append_right]
  have hz : (fun x : Fin 2 => y ((Equiv.refl (Fin (0+2))) (Fin.natAdd 0 x))) = y := by
    funext i
    apply congrArg y
    apply Fin.ext
    simp
  rw [hz]
  rw [Finset.sum_eq_single y]
  · simp only [ite_true, mul_one, inputContract_matrix, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Function.comp_def, join]
    ring
  · intro c hc hcy
    simp [Ne.symm hcy]
  · simp

/-- Attach a full actual pair at the retained input. Its other leg remains a
reference output, so the resulting state is an actual three-qubit gadget. -/
def attachPair {G : Library} (T : Gadget G 1 2) (B : Gadget G 0 2) : Gadget G 0 3 :=
  GadgetComposition.compose B (GadgetTensor.tensor T (GadgetNetwork.identity G 1))

theorem attachPair_matrix {G : Library} (T : Gadget G 1 2) (B : Gadget G 0 2)
    (y : Bits 2) (z : Bits 1) (e : Bits 0) :
    (attachPair T B).matrix (join y z) e =
      ∑ x : Bits 1, T.matrix y x * B.matrix (join x z) e := by
  classical
  rw [attachPair, GadgetComposition.compose_matrix, Matrix.mul_apply]
  rw [sum_bits_join (n := 1) (m := 1)]
  have ht (x w : Bits 1) :
      (GadgetTensor.tensor T (GadgetNetwork.identity G 1)).matrix (join y z) (join x w) =
        T.matrix y x * (if z = w then 1 else 0) := by
    rw [GadgetTensor.tensor_matrix_join, GadgetNetwork.identity_matrix, Matrix.one_apply]
  simp only [ht]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_eq_single z]
  · simp
  · intro w hw hwz
    simp [Ne.symm hwz]
  · simp

end AmplitudeNorm.CompactUnary
