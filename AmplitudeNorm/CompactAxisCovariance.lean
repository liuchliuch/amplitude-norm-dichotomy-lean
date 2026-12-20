import AmplitudeNorm.CompactAxisFrame

/-! Entrywise tensor covariance for literal product-boundary contractions. -/
noncomputable section
namespace AmplitudeNorm.CompactAxis
open MvPolynomial ChoiInputSpecialization

variable {α K : Type*} [Fintype α] [DecidableEq α] [Field K]

def rayEntry (v : K × K) (b : Bool) : K := if b then v.2 else v.1

def transformTensor (M : α → Matrix Bool Bool K) (v : (α → Bool) → K) : (α → Bool) → K :=
  fun x => ∑ y, v y * ∏ i, M i (x i) (y i)

/-- Contravariant action of a local coordinate matrix on a product weight. -/
def transformWeight (M : Matrix Bool Bool K) (v : K × K) : K × K :=
  (∑ b, M b false * rayEntry v b, ∑ b, M b true * rayEntry v b)

theorem rayEntry_transformWeight (M : Matrix Bool Bool K) (v : K × K) (a : Bool) :
    rayEntry (transformWeight M v) a = ∑ b, M b a * rayEntry v b := by
  cases a <;> rfl

theorem boundaryContract_eq_sum_rayEntry (v : (α → Bool) → K) (p : α → K × K) :
    CompactUnary.boundaryContract v p = ∑ x : α → Bool, v x * ∏ i, rayEntry (p i) (x i) := rfl

theorem boundaryContract_transformTensor (M : α → Matrix Bool Bool K)
    (v : (α → Bool) → K) (p : α → K × K) :
    CompactUnary.boundaryContract (transformTensor M v) p =
      CompactUnary.boundaryContract v (fun i => transformWeight (M i) (p i)) := by
  classical
  simp only [boundaryContract_eq_sum_rayEntry, transformTensor,
    Finset.sum_mul, rayEntry_transformWeight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.prod_mul_distrib]
  ring

/-- The full coefficient tensor transports naturally under reordering ports. -/
theorem transformTensor_equiv {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : β → Matrix Bool Bool K) (v : (β → Bool) → K) :
    (fun x : α → Bool => transformTensor M v (x ∘ e.symm)) =
      transformTensor (M ∘ e) (fun y : α → Bool => v (y ∘ e.symm)) := by
  funext x
  unfold transformTensor
  rw [← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl Bool))]
  apply Finset.sum_congr rfl
  intro y hy
  change v (y ∘ e.symm) * _ = v (y ∘ e.symm) * _
  congr 1
  rw [← Equiv.prod_comp e]
  simp

theorem transformTensor_retained {τ : Type*} [Fintype τ] [DecidableEq τ]
    (M : (Bool ⊕ τ) → Matrix Bool Bool K) (v : (Bool ⊕ τ → Bool) → K)
    (a b : Bool) (z : τ → Bool) :
    transformTensor M v (Sum.elim (CompactUnary.retainedBits a b) z) =
      ∑ c : Bool, ∑ d : Bool, M (.inl false) a c * M (.inl true) b d *
        transformTensor (fun p => M (.inr p)) (CompactUnary.tensorSlices v c d) z := by
  classical
  unfold transformTensor
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow Bool τ Bool).symm]
  dsimp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk]
  simp only [Fintype.sum_prod_type, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [← Equiv.sum_comp (Equiv.boolArrowEquivProd Bool).symm]
  dsimp only [Equiv.boolArrowEquivProd, Equiv.coe_fn_symm_mk]
  simp only [Fintype.sum_prod_type, Fintype.prod_bool, CompactUnary.retainedBits,
    Bool.false_eq_true, ite_false, ite_true, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro w hw
  unfold CompactUnary.tensorSlices CompactUnary.retainedBits
  ring

/-- Retained-pair contraction commutes with all local coordinate changes.
Only the two retained matrices remain outside; every other matrix acts on
its own boundary weight. -/
theorem contract_transformTensor_retained {τ : Type*} [Fintype τ] [DecidableEq τ]
    (M : (Bool ⊕ τ) → Matrix Bool Bool K) (v : (Bool ⊕ τ → Bool) → K)
    (p : τ → K × K) (a b : Bool) :
    CompactUnary.boundaryContract (CompactUnary.tensorSlices (transformTensor M v) a b) p =
      ∑ c : Bool, ∑ d : Bool, M (.inl false) a c * M (.inl true) b d *
        CompactUnary.boundaryContract (CompactUnary.tensorSlices v c d)
          (fun q => transformWeight (M (.inr q)) (p q)) := by
  classical
  simp only [boundaryContract_eq_sum_rayEntry, CompactUnary.tensorSlices,
    transformTensor_retained, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have he := boundaryContract_transformTensor (fun q => M (.inr q))
    (CompactUnary.tensorSlices v c d) p
  simp only [boundaryContract_eq_sum_rayEntry] at he
  erw [← he]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  ring

/-- The two sides of the Choi tensor transform by `V†` and `Vᵀ`. -/
def framePortMatrix {n : ℕ} (V : Matrix Bool Bool ℂ) :
    (Fin n ⊕ Fin n) → Matrix Bool Bool ℂ :=
  Sum.elim (fun _ => V.conjTranspose) (fun _ => V.transpose)

theorem choiTensor_inFrame {n : ℕ} (U : QMatrix n) (V : Matrix Bool Bool ℂ) :
    choiTensor (inFrame U V) = transformTensor (framePortMatrix V) (choiTensor U) := by
  classical
  funext s
  unfold transformTensor
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) Bool).symm]
  dsimp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk]
  simp only [Fintype.sum_prod_type, Fintype.prod_sum_type, choiTensor, inFrame,
    Matrix.mul_apply, Matrix.conjTranspose_apply, tensorFrame,
    framePortMatrix, Sum.elim_inl, Sum.elim_inr, Matrix.transpose_apply,
    Function.comp_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  rw [star_prod]
  ring

theorem mixedTensor_inFrame {n : ℕ} (U : QMatrix n) (V : Matrix Bool Bool ℂ) (i j : Fin n) :
    mixedTensor (inFrame U V) i j =
      transformTensor
        (framePortMatrix V ∘ RetainedVariableTransport.retainedEquiv
          (Sum.inl i : Fin n ⊕ Fin n) (Sum.inr j) Sum.inl_ne_inr)
        (mixedTensor U i j) := by
  unfold mixedTensor
  rw [choiTensor_inFrame]
  exact transformTensor_equiv _ _ _

/-- Exact common-frame covariance of the actual retained unary contraction.
The other input weights are acted on by `V`; the other output covectors by
`conj V`. This is a coordinate identity, not a physical use of a frame gate. -/
theorem mixedContract_inFrame {n : ℕ} (U : QMatrix n) (V : Matrix Bool Bool ℂ)
    (i j : Fin n) (p : OtherMixedPorts i j → ℂ × ℂ) :
    mixedContract (inFrame U V) i j p =
      V.conjTranspose.submatrix finTwoEquiv finTwoEquiv *
        mixedContract U i j (fun q => transformWeight (framePortMatrix V q.val) (p q)) *
        V.submatrix finTwoEquiv finTwoEquiv := by
  classical
  ext a b
  have he := contract_transformTensor_retained
    (framePortMatrix V ∘ RetainedVariableTransport.retainedEquiv
      (Sum.inl i : Fin n ⊕ Fin n) (Sum.inr j) Sum.inl_ne_inr)
    (mixedTensor U i j) p (finTwoEquiv a) (finTwoEquiv b)
  rw [← mixedTensor_inFrame] at he
  have hs (f : Bool → ℂ) : (∑ c : Bool, f c) = ∑ c : Fin 2, f (finTwoEquiv c) :=
    (finTwoEquiv.sum_comp f).symm
  simp_rw [hs] at he
  simp only [Function.comp_apply, RetainedVariableTransport.retainedEquiv_false,
    RetainedVariableTransport.retainedEquiv_true, RetainedVariableTransport.retainedEquiv_other,
    framePortMatrix, Sum.elim_inl, Sum.elim_inr, Matrix.transpose_apply] at he
  change CompactUnary.boundaryContract
    (CompactUnary.tensorSlices (mixedTensor (inFrame U V) i j) (finTwoEquiv a) (finTwoEquiv b)) p = _
  rw [he]
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.submatrix_apply,
    mixedContract, boundaryMatrix, mixedCoefficients]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro d hd
  dsimp only [framePortMatrix]
  ring

end AmplitudeNorm.CompactAxis
