import AmplitudeNorm.LiveWireNetwork
import AmplitudeNorm.DaggerLibrary
import AmplitudeNorm.ProductTensorPolynomials

noncomputable section
set_option maxHeartbeats 800000
namespace AmplitudeNorm.CompactBoundary
open CircuitTensor

/-- Parallel preparation of an arbitrary finite family of actual unary gadgets. -/
def productState {G : Library} : (n : ℕ) → (Fin n → Gadget G 0 1) → Gadget G 0 n
  | 0, _ => LiveWireNetwork.prepare G Fin.elim0
  | n+1, P => GadgetTensor.tensor (productState n (fun i => P i.castSucc)) (P (Fin.last n))

/-- Literal product amplitudes, with no normalization or realizability hypothesis. -/
theorem productState_matrix {G : Library} (n : ℕ) (P : Fin n → Gadget G 0 1)
    (x : Bits n) (z : Bits 0) :
    (productState n P).matrix x z = ∏ i, (P i).matrix (fun _ => x i) Fin.elim0 := by
  induction n generalizing z with
  | zero => simp [productState, LiveWireNetwork.prepare_matrix, Subsingleton.elim x Fin.elim0]
  | succ n ih =>
    rw [productState, GadgetTensor.tensor_matrix]
    change (productState n (fun i => P i.castSucc)).matrix (x ∘ left n 1) _ *
      (P (Fin.last n)).matrix (x ∘ right n 1) _ = _
    rw [ih, Fin.prod_univ_castSucc]
    congr 1
    congr 1
    · funext i
      have : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    · exact Subsingleton.elim _ _

/-- The polynomial encoding of an actual product preparation. -/
theorem productState_polynomial {G : Library} (n : ℕ) (P : Fin n → Gadget G 0 1) :
    StateTensorPolynomial.tensorPolynomial (fun x => (productState n P).matrix x Fin.elim0) =
      ∏ i, (MvPolynomial.C ((P i).matrix (fun _ => false) Fin.elim0) +
        MvPolynomial.C ((P i).matrix (fun _ => true) Fin.elim0) * MvPolynomial.X i) := by
  simp_rw [productState_matrix]
  exact ProductTensorPolynomials.tensorPolynomial_product (K := ℂ)
    (fun i b => (P i).matrix (fun _ => b) Fin.elim0)

/-- Adjoints here are actual reversed circuits over the already adjoint-completed library. -/
def productEffect {G : Library} (n : ℕ) (P : Fin n → Gadget (DaggerLibrary.library G) 0 1) :
    Gadget (DaggerLibrary.library G) n 0 := DaggerLibrary.daggerGadget (productState n P)

theorem productEffect_matrix {G : Library} (n : ℕ)
    (P : Fin n → Gadget (DaggerLibrary.library G) 0 1) (x : Bits n) (z : Bits 0) :
    (productEffect n P).matrix z x =
      ∏ i, star ((P i).matrix (fun _ => x i) Fin.elim0) := by
  rw [productEffect, DaggerLibrary.daggerGadget_matrix, Matrix.conjTranspose_apply,
    productState_matrix]
  simp only [star_prod]

/-- Pin every input and every output except the final two in the specified
boundary order. Compilation uses only parallel and sequential actual circuits. -/
def contract {G : Library} {m n r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n)
    (P : Fin m → Gadget (DaggerLibrary.library G) 0 1)
    (Q : Fin r → Gadget (DaggerLibrary.library G) 0 1)
    (order : Fin (r+2) ≃ Fin n) : Gadget (DaggerLibrary.library G) 0 2 :=
  GadgetComposition.compose (GadgetComposition.compose (productState m P) T)
    (LiveWireNetwork.rewire
      (GadgetTensor.tensor (productEffect r Q) (GadgetNetwork.identity _ 2))
      order (Equiv.refl _))

/-- Exact full finite sum. The identity factor retains the two ordered live
outputs; all other output factors are adjoint effects of actual preparations. -/
theorem contract_matrix {G : Library} {m n r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n)
    (P : Fin m → Gadget (DaggerLibrary.library G) 0 1)
    (Q : Fin r → Gadget (DaggerLibrary.library G) 0 1)
    (order : Fin (r+2) ≃ Fin n) (b : Bits 2) (z : Bits 0) :
    (contract T P Q order).matrix b z =
      ∑ y : Bits n, ∑ x : Bits m,
        ((∏ i, star ((Q i).matrix (fun _ => y (order (left r 2 i))) Fin.elim0)) *
          (1 : QMatrix 2) b (y ∘ order ∘ right r 2)) *
          (T.matrix y x * ∏ i, (P i).matrix (fun _ => x i) Fin.elim0) := by
  classical
  unfold contract
  rw [GadgetComposition.compose_matrix, GadgetComposition.compose_matrix,
    Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro y hy
  rw [LiveWireNetwork.rewire_matrix, GadgetTensor.tensor_matrix,
    GadgetNetwork.identity_matrix]
  change ((productEffect r Q).matrix _ _ * (1 : QMatrix 2) _ _) * _ = _
  rw [productEffect_matrix, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [productState_matrix]
  have hb : (b ∘ (Equiv.refl (Fin (0+2)))) ∘ right 0 2 = b := by
    funext i
    change b (right 0 2 i) = b i
    apply congrArg b
    apply Fin.ext
    simp [right]
  rw [hb]
  rfl

/-- Any ordered pair of distinct output ports admits the boundary order used
by `contract`; the remaining ports are its complement in some order. -/
theorem order_for_pair {r : ℕ} (e : Fin 2 ↪ Fin (r+2)) :
    ∃ order : Equiv.Perm (Fin (r+2)), ∀ i, order (right r 2 i) = e i :=
  Equiv.Perm.exists_extending_pair (right r 2) e (right r 2).injective e.injective

end AmplitudeNorm.CompactBoundary
