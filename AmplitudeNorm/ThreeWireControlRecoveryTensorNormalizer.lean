import AmplitudeNorm.ThreeWireControlRecoverySiteAssignment
import AmplitudeNorm.ProductPreserverBasics
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-! A local-Pauli normalizer preserves product matrices and hence product
vectors. This supplies the contrapositive native-entangler nonlocal witness. -/
noncomputable section
namespace AmplitudeNorm.ThreeWireControlRecovery
open ConditionalHopping
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}

theorem localJ_eq_zX : localJ = z*localX := by
  ext a b
  cases a <;> cases b <;>
    norm_num [localJ, localX, z, lower, raise, Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply]

theorem binary_matrix_decomposition (C : Matrix Bool Bool ℂ) :
    C = ((C false false+C true true)/2) • (1 : Matrix Bool Bool ℂ) +
      ((C false true+C true false)/2) • localX +
      ((C false false-C true true)/2) • z +
      ((C false true-C true false)/2) • localJ := by
  ext a b
  cases a <;> cases b <;>
    simp [localJ, localX, z, lower, raise, Matrix.single_apply, Matrix.diagonal_apply] <;> ring

/-- A transported X/Z pair assigned to one site transports the entire unary
matrix algebra to that site, by an explicit four-term matrix decomposition. -/
theorem local_matrix_image (Φ : QMatrix n ≃ₐ[ℂ] QMatrix n) (i j : Fin n)
    (A B : Matrix Bool Bool ℂ) (hX : Φ (atSite i localX)=atSite j A)
    (hZ : Φ (atSite i z)=atSite j B) (C : Matrix Bool Bool ℂ) :
    ∃ D : Matrix Bool Bool ℂ, Φ (atSite i C)=atSite j D := by
  have hJ : Φ (atSite i localJ)=atSite j (B*A) := by
    rw [localJ_eq_zX, atSite_mul, map_mul, hZ, hX, ← atSite_mul]
  refine ⟨((C false false+C true true)/2) • 1 + ((C false true+C true false)/2) • A +
    ((C false false-C true true)/2) • B + ((C false true-C true false)/2) • (B*A), ?_⟩
  conv_lhs => rw [binary_matrix_decomposition C]
  simp only [atSite_add, atSite_complex_smul, atSite_one, map_add, map_smul, map_one, hX, hZ, hJ]

theorem productMatrix_one : productMatrix (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) = 1 := by
  classical
  ext y x
  simp only [productMatrix, Matrix.one_apply]
  rw [Finset.prod_boole]
  have he : (∀ i ∈ (Finset.univ : Finset (Fin n)), y i = x i) ↔ y = x := by
    simp only [Finset.mem_univ, forall_true_left]
    exact funext_iff.symm
  simp only [he]

/-- Tensor products are generated multiplicatively by the actual single-site
matrix subalgebras; no arbitrary tensor-product gate is added physically. -/
theorem productMatrix_mem_monoid (S : Submonoid (QMatrix n))
    (A : Fin n → Matrix Bool Bool ℂ) (hA : ∀ i, atSite i (A i) ∈ S) : productMatrix A ∈ S := by
  classical
  have hpartial (T : Finset (Fin n)) : productMatrix (fun i => if i ∈ T then A i else 1) ∈ S := by
    induction T using Finset.induction_on with
    | empty => simpa only [Finset.notMem_empty, ite_false, productMatrix_one] using S.one_mem
    | @insert i T hi ih =>
      have h := S.mul_mem (hA i) ih
      change productMatrix (Function.update (fun _ => 1) i (A i)) *
        productMatrix (fun j => if j ∈ T then A j else 1) ∈ S at h
      rw [productMatrix_mul] at h
      have he : (fun j => Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) i (A i) j *
          (if j ∈ T then A j else 1)) = (fun j => if j ∈ insert i T then A j else 1) := by
        funext j
        by_cases hji : j=i
        · subst j; simp [hi]
        · simp [Function.update_of_ne hji, hji]
      rwa [he] at h
  simpa using hpartial Finset.univ

def tensorMatrixMonoid (n : ℕ) : Submonoid (QMatrix n) where
  carrier := {M | ∃ A : Fin n → Matrix Bool Bool ℂ, M = productMatrix A}
  one_mem' := ⟨fun _ => 1, productMatrix_one.symm⟩
  mul_mem' := by
    rintro M N ⟨A,rfl⟩ ⟨B,rfl⟩
    exact ⟨fun i => A i*B i, productMatrix_mul A B⟩

/-- Local X/Z normalizer containment automatically preserves every tensor
matrix. Site injectivity is not needed for this forward implication. -/
theorem tensor_image_of_local (Φ : QMatrix n ≃ₐ[ℂ] QMatrix n)
    (htrace : ∀ M, Matrix.trace (Φ M)=Matrix.trace M)
    (hlocal : ∀ i, Φ (atSite i localX) ∈ localPauliSpace n ∧ Φ (atSite i z) ∈ localPauliSpace n)
    (C : Fin n → Matrix Bool Bool ℂ) :
    ∃ D : Fin n → Matrix Bool Bool ℂ, Φ (productMatrix C)=productMatrix D := by
  have h : productMatrix C ∈ (tensorMatrixMonoid n).comap Φ.toMonoidHom := by
    apply productMatrix_mem_monoid
    intro i
    obtain ⟨j,A,B,_,_,_,_,_,_,_,hX,hZ⟩ := local_pair_images Φ htrace hlocal i
    obtain ⟨D,hD⟩ := local_matrix_image Φ i j A B hX hZ (C i)
    exact ⟨Function.update (fun _ => 1) j D, hD⟩
  exact h

def rankOne (v : Bits n → ℂ) : QMatrix n := Matrix.vecMulVec v (star v)

theorem rankOne_conjugate (U : QMatrix n) (v : Bits n → ℂ) :
    U * rankOne v * U.conjTranspose = rankOne (U.mulVec v) := by
  rw [rankOne, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose, star_star]
  rfl

theorem rankOne_product (v : Bits n → ℂ) (hv : IsProductVector v) :
    ∃ c : ℂ, ∃ A : Fin n → Matrix Bool Bool ℂ, rankOne v = c • productMatrix A := by
  obtain ⟨c,f,hf⟩ := hv
  refine ⟨c*star c, fun i => Matrix.vecMulVec (f i) (star (f i)), ?_⟩
  ext y x
  simp only [rankOne, Matrix.vecMulVec_apply, Pi.star_apply, hf, star_mul, star_prod,
    Matrix.smul_apply, smul_eq_mul, productMatrix, Finset.prod_mul_distrib]
  ring

/-- A vector with tensor-product rank-one density is a literal product vector.
This uses a nonzero pivot, handling the zero vector separately. -/
theorem product_of_rankOne_tensor (v : Bits n → ℂ) (c : ℂ)
    (A : Fin n → Matrix Bool Bool ℂ) (he : rankOne v = c • productMatrix A) : IsProductVector v := by
  by_cases hv : v = 0
  · rw [hv]; exact ProductPreserverBasics.product_zero
  obtain ⟨x₀,hx₀⟩ := Function.ne_iff.mp hv
  have hx : v x₀ ≠ 0 := hx₀
  refine ⟨c / star (v x₀), fun i b => A i b (x₀ i), ?_⟩
  intro y
  have h := congrArg (fun M : QMatrix n => M y x₀) he
  change v y * star (v x₀) = c * ∏ i, A i (y i) (x₀ i) at h
  calc
    v y = (c * ∏ i, A i (y i) (x₀ i)) / star (v x₀) :=
      (eq_div_iff (star_ne_zero.mpr hx)).mpr h
    _ = _ := by ring

def unitaryConj (U : QMatrix n) (hl : U.conjTranspose*U=1) (hr : U*U.conjTranspose=1) :
    QMatrix n ≃ₐ[ℂ] QMatrix n :=
  (Unitary.conjStarAlgAut ℂ (QMatrix n) ⟨U, ⟨hl,hr⟩⟩).toAlgEquiv

@[simp] theorem unitaryConj_apply (U : QMatrix n) (hl hr) (M : QMatrix n) :
    unitaryConj U hl hr M = U*M*U.conjTranspose := rfl

theorem unitaryConj_trace (U : QMatrix n) (hl hr) (M : QMatrix n) :
    Matrix.trace (unitaryConj U hl hr M) = Matrix.trace M := by
  rw [unitaryConj_apply, Matrix.trace_mul_comm (U*M) U.conjTranspose, ← mul_assoc, hl, one_mul]

/-- A unitary whose transported local X/Z matrices are all local preserves
every product vector. This is proved through rank-one density factorization,
not by assuming a local-unitary/permutation decomposition. -/
theorem product_preserving_of_local_conjugates (U : QMatrix n)
    (hl : U.conjTranspose*U=1) (hr : U*U.conjTranspose=1)
    (hlocal : ∀ i, U*atSite i localX*U.conjTranspose ∈ localPauliSpace n ∧
      U*atSite i z*U.conjTranspose ∈ localPauliSpace n) : IsProductPreserving U := by
  intro v hv _
  obtain ⟨c,A,hA⟩ := rankOne_product v hv
  let Φ := unitaryConj U hl hr
  obtain ⟨B,hB⟩ := tensor_image_of_local Φ (unitaryConj_trace U hl hr) hlocal A
  apply product_of_rankOne_tensor (U.mulVec v) c B
  rw [← rankOne_conjugate]
  change Φ (rankOne v) = c • productMatrix B
  rw [hA, map_smul, hB]

/-- The native-entangler nonlocal witness: at least one actual transported
local Pauli has a nonlocal tensor coefficient. No witness is supplied. -/
theorem exists_nonlocal_conjugate (U : QMatrix n)
    (hl : U.conjTranspose*U=1) (hr : U*U.conjTranspose=1) (hU : ¬ IsProductPreserving U) :
    ∃ i : Fin n, U*atSite i localX*U.conjTranspose ∉ localPauliSpace n ∨
      U*atSite i z*U.conjTranspose ∉ localPauliSpace n := by
  by_contra hn
  apply hU
  apply product_preserving_of_local_conjugates U hl hr
  intro i
  constructor
  · by_contra hi
    exact hn ⟨i,Or.inl hi⟩
  · by_contra hi
    exact hn ⟨i,Or.inr hi⟩

end AmplitudeNorm.ThreeWireControlRecovery
