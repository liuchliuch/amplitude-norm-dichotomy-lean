import AmplitudeNorm.CompactBoundaryProducts
import AmplitudeNorm.SymbolicMinorSpecialization

noncomputable section
namespace AmplitudeNorm.CompactBoundary
open CircuitTensor

/-- Coordinate equivalence determined by the literal boundary order. -/
def orderedBitsEquiv {n r : ℕ} (order : Fin (r+2) ≃ Fin n) :
    Bits r × Bits 2 ≃ Bits n where
  toFun p := join p.1 p.2 ∘ order.symm
  invFun y := (y ∘ order ∘ left r 2, y ∘ order ∘ right r 2)
  left_inv p := by
    apply Prod.ext <;> funext i <;> simp [Function.comp_def, join, left, right]
  right_inv y := by
    funext i
    change join ((y ∘ order) ∘ left r 2) ((y ∘ order) ∘ right r 2) (order.symm i) = y i
    rw [join_split]
    simp

/-- Exact coefficient contraction with only the pinned bits summed. -/
theorem contract_matrix_join {G : Library} {m n r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n)
    (P : Fin m → Gadget (DaggerLibrary.library G) 0 1)
    (Q : Fin r → Gadget (DaggerLibrary.library G) 0 1)
    (order : Fin (r+2) ≃ Fin n) (b : Bits 2) (z : Bits 0) :
    (contract T P Q order).matrix b z =
      ∑ a : Bits r, ∑ x : Bits m,
        T.matrix (join a b ∘ order.symm) x *
          (∏ i, star ((Q i).matrix (fun _ => a i) Fin.elim0)) *
          ∏ i, (P i).matrix (fun _ => x i) Fin.elim0 := by
  classical
  rw [contract_matrix, ← Equiv.sum_comp (orderedBitsEquiv order)]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Matrix.one_apply]
  simp only [orderedBitsEquiv, Equiv.coe_fn_mk, Function.comp_def,
    Equiv.symm_apply_apply]
  simp only [join, left, right, Function.Embedding.coeFn_mk, Fin.append_left, Fin.append_right]
  rw [Finset.sum_eq_single b]
  · apply Finset.sum_congr rfl
    intro x hx
    simp only [ite_true, mul_one]
    change _ * (T.matrix (join a b ∘ order.symm) x * _) = _
    simp only [join, Function.comp_def]
    ring
  · intro c hc hcb
    simp [Ne.symm hcb]
  · simp

/-- A Boolean-retained tensor in the exact shape used by homogeneous minors. -/
def boundaryTensor {G : Library} {m n r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n) (order : Fin (r+2) ≃ Fin n) :
    (Bool ⊕ (Fin r ⊕ Fin m) → Bool) → ℂ := fun s =>
  T.matrix (join (fun i => s (.inr (.inl i)))
    (fun i => s (.inl (finTwoEquiv i))) ∘ order.symm)
    (fun i => s (.inr (.inr i)))

/-- Literal boundary weights, including conjugation on output effects. -/
def boundaryWeights {G : Library} {m r : ℕ}
    (P : Fin m → Gadget (DaggerLibrary.library G) 0 1)
    (Q : Fin r → Gadget (DaggerLibrary.library G) 0 1) : (Fin r ⊕ Fin m) → Bool → ℂ :=
  Sum.elim (fun i b => star ((Q i).matrix (fun _ => b) Fin.elim0))
    (fun i b => (P i).matrix (fun _ => b) Fin.elim0)

/-- Exact arbitrary-coordinate bridge to homogeneous tensor contraction.
No nonzero coordinate or affine chart assumption occurs. -/
theorem contract_matrix_homogeneous {G : Library} {m n r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n)
    (P : Fin m → Gadget (DaggerLibrary.library G) 0 1)
    (Q : Fin r → Gadget (DaggerLibrary.library G) 0 1)
    (order : Fin (r+2) ≃ Fin n) (b : Bool → Bool) :
    (contract T P Q order).matrix (b ∘ finTwoEquiv) Fin.elim0 =
      ∑ s : Fin r ⊕ Fin m → Bool,
        boundaryTensor T order (Sum.elim b s) * ∏ i, boundaryWeights P Q i (s i) := by
  rw [contract_matrix_join, ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin r) (Fin m) Bool).symm]
  simp only [Fintype.sum_prod_type, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk,
    boundaryTensor, boundaryWeights, Sum.elim_inl, Sum.elim_inr, Fintype.prod_sum_type]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro x hx
  exact mul_assoc _ _ _

open MvPolynomial StateTensorPolynomial ChoiInputSpecialization

/-- Keeping the two Boolean output coordinates is exactly specializing the
remaining inputs, without a change of the original tensor coefficients. -/
theorem keepTwo_bool_tensor {τ : Type*} [Fintype τ] [DecidableEq τ]
    (v : (Bool ⊕ τ → Bool) → ℂ) (t : τ → ℂ) :
    SymbolicMinorSpecialization.keepTwo (Sum.inl false) (Sum.inl true)
      (Sum.elim (fun _ => 0) t) (tensorPolynomial v) =
    tensorPolynomial (fun b : Bool → Bool =>
      ∑ s : τ → Bool, v (Sum.elim b s) * ∏ i, if s i then t i else 1) := by
  have he : SymbolicMinorSpecialization.keepTwo (Sum.inl false) (Sum.inl true)
      (Sum.elim (fun _ => 0) t) = (inputSpecialization t :
        MvPolynomial (Bool ⊕ τ) ℂ →+* MvPolynomial Bool ℂ) := by
    ext k
    · simp [inputSpecialization]
    · cases k with
      | inl b => cases b <;> simp [SymbolicMinorSpecialization.keepTwo, inputSpecialization]
      | inr i => simp [SymbolicMinorSpecialization.keepTwo, inputSpecialization]
  rw [he]
  let U : Matrix (Bool → Bool) (τ → Bool) ℂ := fun b s => v (Sum.elim b s)
  have hv : choiTensor U = v := by
    funext s
    change v (Sum.elim (s ∘ Sum.inl) (s ∘ Sum.inr)) = v s
    congr 1
    funext i
    cases i <;> rfl
  rw [← hv, specialize_choi_tensor]
  rfl

/-- Affine-coordinate specialization of the actual contraction polynomial,
including all scalar factors explicitly. -/
theorem contract_polynomial_affine {G : Library} {m n r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n)
    (P : Fin m → Gadget (DaggerLibrary.library G) 0 1)
    (Q : Fin r → Gadget (DaggerLibrary.library G) 0 1)
    (order : Fin (r+2) ≃ Fin n) (c t : Fin r ⊕ Fin m → ℂ)
    (hw : ∀ i b, boundaryWeights P Q i b = c i * (if b then t i else 1)) :
    tensorPolynomial (fun b : Bool → Bool =>
      (contract T P Q order).matrix (b ∘ finTwoEquiv) Fin.elim0) =
    C (∏ i, c i) *
      SymbolicMinorSpecialization.keepTwo (Sum.inl false) (Sum.inl true)
        (Sum.elim (fun _ => 0) t) (tensorPolynomial (boundaryTensor T order)) := by
  rw [keepTwo_bool_tensor]
  have he : (fun b : Bool → Bool =>
      (contract T P Q order).matrix (b ∘ finTwoEquiv) Fin.elim0) =
      (∏ i, c i) • (fun b : Bool → Bool =>
        ∑ s : Fin r ⊕ Fin m → Bool, boundaryTensor T order (Sum.elim b s) *
          ∏ i, if s i then t i else 1) := by
    funext b
    rw [contract_matrix_homogeneous]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    simp_rw [hw]
    rw [Finset.prod_mul_distrib]
    ring
  rw [he, ProductTensorPolynomials.tensorPolynomial_smul]

/-- Consequently the actual determinant is the evaluated symbolic minor
multiplied by the square of the product of boundary scales. -/
theorem contract_polynomialDet_affine {G : Library} {m n r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n)
    (P : Fin m → Gadget (DaggerLibrary.library G) 0 1)
    (Q : Fin r → Gadget (DaggerLibrary.library G) 0 1)
    (order : Fin (r+2) ≃ Fin n) (c t : Fin r ⊕ Fin m → ℂ)
    (hw : ∀ i b, boundaryWeights P Q i b = c i * (if b then t i else 1)) :
    BinaryCoefficients.polynomialDet (tensorPolynomial (fun b : Bool → Bool =>
      (contract T P Q order).matrix (b ∘ finTwoEquiv) Fin.elim0)) =
    (∏ i, c i)^2 * eval
      (fun k : {p : Bool ⊕ (Fin r ⊕ Fin m) // p ≠ Sum.inl false ∧ p ≠ Sum.inl true} =>
        Sum.elim (fun _ => 0) t k.val)
      (TensorFactorMinor.symbolicMinor (Sum.inl false) (Sum.inl true) (by simp)
        (tensorPolynomial (boundaryTensor T order))) := by
  rw [contract_polynomial_affine T P Q order c t hw,
    BinaryCoefficients.polynomialDet_C_mul,
    SymbolicMinorSpecialization.polynomialDet_keepTwo _ _ (by simp)]

end AmplitudeNorm.CompactBoundary
