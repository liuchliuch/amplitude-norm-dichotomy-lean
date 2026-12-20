import AmplitudeNorm.ProductTensorPolynomials
import AmplitudeNorm.ProductPreserverBasics

/-! # Physical product inputs and exact Choi-polynomial specialization -/
namespace AmplitudeNorm.ChoiInputSpecialization
open MvPolynomial StateTensorPolynomial ProductTensorPolynomials
variable {K I O : Type*} [Field K]

noncomputable def inputSpecialization (t : I → K) :
    MvPolynomial (O ⊕ I) K →+* MvPolynomial O K :=
  eval₂Hom C (Sum.elim X (fun i => C (t i)))

theorem eval_inputSpecialization (P : MvPolynomial (O ⊕ I) K) (t : I → K) (s : O → K) :
    eval s (inputSpecialization t P) = eval (Sum.elim s t) P := by
  have he : (eval s).comp (inputSpecialization t) = eval (Sum.elim s t) := by
    ext x
    · simp [inputSpecialization]
    · cases x <;> simp [inputSpecialization]
  exact DFunLike.congr_fun he P

/-- Output ports occur first in this Choi-polynomial convention. -/
def choiTensor (U : Matrix (O → Bool) (I → Bool) K) : (O ⊕ I → Bool) → K :=
  fun z => U (z ∘ Sum.inl) (z ∘ Sum.inr)

/-- Specializing input variables is exactly application of the physical matrix
to the corresponding affine-chart product input. -/
theorem specialize_choi_tensor [Infinite K] [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O]
    (U : Matrix (O → Bool) (I → Bool) K) (t : I → K) :
    inputSpecialization t (tensorPolynomial (choiTensor U)) =
      tensorPolynomial (U.mulVec (fun x : I → Bool => ∏ i, if x i then t i else 1)) := by
  apply MvPolynomial.funext
  intro s
  rw [eval_inputSpecialization, eval_tensorPolynomial, eval_tensorPolynomial]
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow O I Bool).symm]
  dsimp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk]
  simp only [Fintype.sum_prod_type,
    choiTensor, Function.comp_def, Sum.elim_inl, Sum.elim_inr, Fintype.prod_sum_type,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  rw [mul_assoc]
  congr 1
  exact mul_comm _ _

/-- The original normalized product-preserver predicate forces every input
specialization of the actual Choi polynomial to split into output unaries. -/
theorem product_preserver_specializations {n : ℕ} (U : QMatrix n)
    (hU : IsProductPreserving U) (t : Fin n → ℂ) :
    ∃ c : ℂ, ∃ f : Fin n → Bool → ℂ,
      inputSpecialization t (tensorPolynomial (choiTensor U)) =
        C c * ∏ i, (C (f i false) + C (f i true) * X i) := by
  rw [specialize_choi_tensor]
  exact (physical_product_iff_polynomial _).mp
    (ProductPreserverBasics.preserves_affine_product_input U hU t)

end AmplitudeNorm.ChoiInputSpecialization
