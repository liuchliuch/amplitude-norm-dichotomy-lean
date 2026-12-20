import AmplitudeNorm.GadgetContraction
import AmplitudeNorm.CircuitTensor

/-! Resource extraction for actual physical gadgets, on the entire data space.
No resource preparation or exact extraction certificate is asserted here. -/
namespace AmplitudeNorm.PhysicalExtraction
open scoped BigOperators
open WithLp

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- The finite-coordinate tensor of a resource and an arbitrary data vector. -/
noncomputable def tensor (r : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    EuclideanSpace ℂ (α × β) := toLp 2 (fun ax => r ax.1 * v ax.2)

omit [Fintype α] [Fintype β] in
@[simp] theorem tensor_apply (r : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β)
    (a : α) (x : β) : tensor r v (a,x) = r a * v x := rfl

theorem tensor_norm (r : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    ‖tensor r v‖ = ‖r‖ * ‖v‖ := by
  have hs : ‖tensor r v‖ ^ 2 = (‖r‖ * ‖v‖) ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, mul_pow, tensor, norm_mul]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith [norm_nonneg (tensor r v), norm_nonneg r, norm_nonneg v,
    mul_nonneg (norm_nonneg r) (norm_nonneg v)]

omit [Fintype α] [Fintype β] in
@[simp] theorem tensor_sub (r s : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    tensor (r-s) v = tensor r v - tensor s v := by
  apply PiLp.ext
  intro ax
  change (r ax.1 - s ax.1) * v ax.2 = _
  exact sub_mul _ _ _

/-- Contract the resource input coordinates of a rectangular matrix. -/
noncomputable def extracted (D : Matrix γ (α × β) ℂ) (r : EuclideanSpace ℂ α) :
    Matrix γ β ℂ := fun y x => ∑ a, D y (a,x) * r a

variable [DecidableEq α] [DecidableEq β]

omit [Fintype γ] in
theorem extracted_apply (D : Matrix γ (α × β) ℂ) (r : EuclideanSpace ℂ α)
    (v : EuclideanSpace ℂ β) :
    Matrix.toEuclideanLin (extracted D r) v = Matrix.toEuclideanLin D (tensor r v) := by
  classical
  apply PiLp.ext
  intro y
  change (∑ x, (∑ a, D y (a,x) * r a) * v x) =
    ∑ ax, D y ax * (r ax.1 * v ax.2)
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Fintype.sum_prod_type]

theorem extracted_error (D : Matrix γ (α × β) ℂ)
    (hD : ∀ w : EuclideanSpace ℂ (α × β), ‖Matrix.toEuclideanLin D w‖ ≤ ‖w‖)
    (r s : EuclideanSpace ℂ α) (v : EuclideanSpace ℂ β) :
    ‖Matrix.toEuclideanLin (extracted D r) v -
      Matrix.toEuclideanLin (extracted D s) v‖ ≤ ‖r-s‖ * ‖v‖ := by
  rw [extracted_apply, extracted_apply, ← map_sub, ← tensor_sub]
  exact (hD _).trans_eq (tensor_norm _ _)

/-- Split physical wires into resource wires followed by data wires. -/
def bitsEquiv (k n : ℕ) : (Bits k × Bits n) ≃ Bits (k+n) where
  toFun ax := CircuitTensor.join ax.1 ax.2
  invFun z := (z ∘ CircuitTensor.left k n, z ∘ CircuitTensor.right k n)
  left_inv ax := by simp
  right_inv z := CircuitTensor.join_split z

/-- Reindexing a full tensor input preserves its Euclidean norm. -/
noncomputable def reindex (e : α ≃ β) (v : EuclideanSpace ℂ α) :
    EuclideanSpace ℂ β := toLp 2 (fun b => v (e.symm b))

omit [DecidableEq α] [DecidableEq β] in
theorem reindex_norm (e : α ≃ β) (v : EuclideanSpace ℂ α) :
    ‖reindex e v‖ = ‖v‖ := by
  have hs : ‖reindex e v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, reindex]
    exact Equiv.sum_comp e.symm (fun a => ‖v a‖ ^ 2)
  nlinarith [norm_nonneg (reindex e v), norm_nonneg v]

omit [Fintype γ] in
theorem reindex_matrix_apply (e : α ≃ β) (D : Matrix γ β ℂ)
    (v : EuclideanSpace ℂ α) :
    Matrix.toEuclideanLin (fun y a => D y (e a)) v =
      Matrix.toEuclideanLin D (reindex e v) := by
  classical
  apply PiLp.ext
  intro y
  change (∑ a, D y (e a) * v a) = ∑ b, D y b * v (e.symm b)
  simpa using (Equiv.sum_comp e (fun b => D y b * v (e.symm b)))

/-- The physical extracted matrix, with the first block occupied by the resource. -/
noncomputable def gadgetExtracted {G : Library} {k n p : ℕ}
    (T : Gadget G (k+n) p) (r : EuclideanSpace ℂ (Bits k)) :
    Matrix (Bits p) (Bits n) ℂ :=
  extracted (fun y ax => T.matrix y (CircuitTensor.join ax.1 ax.2)) r

/-- The actual physical gadget implies the full-input resource perturbation bound.
The data vector is arbitrary, including vectors outside any encoded subspace. -/
theorem gadget_extraction_error {G : Library} {k n p : ℕ}
    (T : Gadget G (k+n) p) (r s : EuclideanSpace ℂ (Bits k))
    (v : EuclideanSpace ℂ (Bits n)) :
    ‖Matrix.toEuclideanLin (gadgetExtracted T r) v -
      Matrix.toEuclideanLin (gadgetExtracted T s) v‖ ≤ ‖r-s‖ * ‖v‖ := by
  apply extracted_error
  intro w
  change ‖Matrix.toEuclideanLin (fun y a => T.matrix y (bitsEquiv k n a)) w‖ ≤ ‖w‖
  rw [reindex_matrix_apply]
  exact (T.norm_le _).trans_eq (reindex_norm _ _)

/-- Continuous operator on the unrestricted data Hilbert space. -/
noncomputable def gadgetOperator {G : Library} {k n p : ℕ}
    (T : Gadget G (k+n) p) (r : EuclideanSpace ℂ (Bits k)) :
    EuclideanSpace ℂ (Bits n) →L[ℂ] EuclideanSpace ℂ (Bits p) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (gadgetExtracted T r))

/-- Operator-norm resource error for the actual physical gadget. -/
theorem gadget_operator_error {G : Library} {k n p : ℕ}
    (T : Gadget G (k+n) p) (r s : EuclideanSpace ℂ (Bits k)) :
    ‖gadgetOperator T r - gadgetOperator T s‖ ≤ ‖r-s‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  exact gadget_extraction_error T r s v

end AmplitudeNorm.PhysicalExtraction
