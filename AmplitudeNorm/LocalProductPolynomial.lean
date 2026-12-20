import AmplitudeNorm.LocalProductMatrices
import AmplitudeNorm.ChoiInputSpecialization

namespace AmplitudeNorm.LocalProductPolynomial
open MvPolynomial StateTensorPolynomial ProductTensorPolynomials ChoiInputSpecialization
open LocalProductMatrices

noncomputable def localProductMatrix {n : ℕ} (p : Equiv.Perm (Fin n)) (c : ℂ)
    (A : Fin n → Matrix Bool Bool ℂ) : QMatrix n :=
  fun y x => c * ∏ i, A i (y (p i)) (x i)

noncomputable def pairPolynomial {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n)
    (A : Matrix Bool Bool ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  C (A false false) + C (A true false) * X (Sum.inl (p i)) +
    C (A false true) * X (Sum.inr i) + C (A true true) * X (Sum.inl (p i)) * X (Sum.inr i)

theorem localProduct_affine_input {n : ℕ} (p : Equiv.Perm (Fin n)) (c : ℂ)
    (A : Fin n → Matrix Bool Bool ℂ) (t : Fin n → ℂ) :
    (localProductMatrix p c A).mulVec (fun x => ∏ i, if x i then t i else 1) =
      c • (fun y => ∏ j, (A (p.symm j) (y j) false + A (p.symm j) (y j) true * t (p.symm j))) := by
  funext y
  have h := mulVec_local_product (localProductMatrix p c A) p c 1 A
    (fun i b => if b then t i else 1) (fun _ _ => rfl) y
  simp only [one_mul, mul_one, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte] at h
  rw [h]
  change c * _ = c * _
  congr 1
  have hp := Equiv.prod_comp p (fun j =>
    A (p.symm j) (y j) false + A (p.symm j) (y j) true * t (p.symm j))
  simpa only [Equiv.symm_apply_apply, add_comm] using hp

/-- The exact Choi polynomial of a wire-permuted product of unary matrices. -/
theorem choi_localProduct_polynomial {n : ℕ} (p : Equiv.Perm (Fin n)) (c : ℂ)
    (A : Fin n → Matrix Bool Bool ℂ) :
    tensorPolynomial (choiTensor (localProductMatrix p c A)) =
      C c * ∏ i, pairPolynomial p i (A i) := by
  apply MvPolynomial.funext
  intro z
  let s := fun i => z (Sum.inl i)
  let t := fun i => z (Sum.inr i)
  have hz : Sum.elim s t = z := by funext k; cases k <;> rfl
  rw [← hz, ← eval_inputSpecialization, specialize_choi_tensor, localProduct_affine_input,
    tensorPolynomial_smul]
  rw [tensorPolynomial_product (fun j b => A (p.symm j) b false + A (p.symm j) b true * t (p.symm j))]
  simp only [map_mul, map_prod, map_add, eval_C, eval_X, pairPolynomial]
  have hp := Equiv.prod_comp p (fun j =>
    A (p.symm j) false false + A (p.symm j) false true * t (p.symm j) +
      (A (p.symm j) true false + A (p.symm j) true true * t (p.symm j)) * s j)
  rw [← hp]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  ring

end AmplitudeNorm.LocalProductPolynomial
