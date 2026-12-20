import AmplitudeNorm.TensorFactorBalance
import AmplitudeNorm.StateTensorPolynomial
import AmplitudeNorm.StateTensorFactors
import Mathlib.Logic.Equiv.Prod

/-! # Actual tensor factorization and unitary Choi factor balance
The matrices below are constructed from literal coefficient arrays on a port
partition. The Kronecker factorization is proved entrywise, not assumed.
-/
namespace AmplitudeNorm.ChoiTensorFactors
open scoped Matrix Kronecker
variable {I O : Type*}

abbrev InputPart (S : I ⊕ O → Prop) := {i : I // S (Sum.inl i)}
abbrev OutputPart (S : I ⊕ O → Prop) := {o : O // S (Sum.inr o)}

/-- Place input and output bits on one chosen set of Choi ports. -/
def partAssignment (S : I ⊕ O → Prop)
    (x : InputPart S → Bool) (y : OutputPart S → Bool) : {p // S p} → Bool
  | ⟨Sum.inl i, h⟩ => x ⟨i, h⟩
  | ⟨Sum.inr o, h⟩ => y ⟨o, h⟩

def tensorMatrix (v : (I ⊕ O → Bool) → ℂ) : Matrix (O → Bool) (I → Bool) ℂ :=
  fun y x => v (Sum.elim x y)

def partMatrix (S : I ⊕ O → Prop) (v : ({p // S p} → Bool) → ℂ) :
    Matrix (OutputPart S → Bool) (InputPart S → Bool) ℂ :=
  fun y x => v (partAssignment S x y)

/-- Splitting the input and output bit strings exposes the literal Kronecker
product associated with a tensor port partition. -/
theorem tensorMatrix_partition (S : I ⊕ O → Prop) [DecidablePred S]
    (v : (I ⊕ O → Bool) → ℂ)
    (a : ({p // S p} → Bool) → ℂ) (b : ({p // ¬ S p} → Bool) → ℂ)
    (hv : ∀ z, v z = a (fun p => z p.val) * b (fun p => z p.val)) :
    (tensorMatrix v).submatrix
      (Equiv.piEquivPiSubtypeProd (fun o => S (Sum.inr o)) (fun _ => Bool)).symm
      (Equiv.piEquivPiSubtypeProd (fun i => S (Sum.inl i)) (fun _ => Bool)).symm =
      partMatrix S a ⊗ₖ partMatrix (fun p => ¬ S p) b := by
  ext y x
  change v _ = a _ * b _
  rw [hv]
  congr 1
  · congr 1
    funext p
    rcases p with ⟨i | o, hp⟩ <;>
      simp [partAssignment, Equiv.piEquivPiSubtypeProd, hp]
  · congr 1
    funext p
    rcases p with ⟨i | o, hp⟩ <;>
      simp [partAssignment, Equiv.piEquivPiSubtypeProd, hp]

/-- Independent row/column equivalences preserve both Gram identities. -/
theorem submatrix_unitary {R C R' C' : Type*}
    [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    [DecidableEq R] [DecidableEq C] [DecidableEq R'] [DecidableEq C']
    (U : Matrix R C ℂ) (er : R' ≃ R) (ec : C' ≃ C)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1) :
    (U.submatrix er ec).conjTranspose * U.submatrix er ec = 1 ∧
      U.submatrix er ec * (U.submatrix er ec).conjTranspose = 1 := by
  constructor
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hl, Matrix.submatrix_one_equiv]
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hr, Matrix.submatrix_one_equiv]

/-- Existing *state-tensor* factors of a unitary automatically give balanced
input/output port sets and positive scalar-unitary matrices. The matrix tensor
factorization is derived from the coefficient identity hv. -/
theorem balanced_actual_tensor_factors [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O]
    (S : I ⊕ O → Prop) [DecidablePred S]
    (v : (I ⊕ O → Bool) → ℂ)
    (a : ({p // S p} → Bool) → ℂ) (b : ({p // ¬ S p} → Bool) → ℂ)
    (hv : ∀ z, v z = a (fun p => z p.val) * b (fun p => z p.val))
    (hl : (tensorMatrix v).conjTranspose * tensorMatrix v = 1)
    (hr : tensorMatrix v * (tensorMatrix v).conjTranspose = 1) :
    Fintype.card (OutputPart S) = Fintype.card (InputPart S) ∧
    Fintype.card (OutputPart (fun p => ¬ S p)) = Fintype.card (InputPart (fun p => ¬ S p)) ∧
    ∃ t : ℝ, 0 < t ∧
      (partMatrix S a).conjTranspose * partMatrix S a = (t : ℂ) • 1 ∧
      partMatrix S a * (partMatrix S a).conjTranspose = (t : ℂ) • 1 ∧
      (partMatrix (fun p => ¬ S p) b).conjTranspose * partMatrix (fun p => ¬ S p) b =
        ((t : ℂ)⁻¹) • 1 ∧
      partMatrix (fun p => ¬ S p) b * (partMatrix (fun p => ¬ S p) b).conjTranspose =
        ((t : ℂ)⁻¹) • 1 := by
  classical
  obtain ⟨hleft, hright⟩ := submatrix_unitary (tensorMatrix v)
    (Equiv.piEquivPiSubtypeProd (fun o => S (Sum.inr o)) (fun _ => Bool)).symm
    (Equiv.piEquivPiSubtypeProd (fun i => S (Sum.inl i)) (fun _ => Bool)).symm hl hr
  rw [tensorMatrix_partition S v a b hv] at hleft hright
  obtain ⟨hcard, hcard', ht⟩ := TensorFactorBalance.balanced_positive_factors
    (partMatrix S a) (partMatrix (fun p => ¬ S p) b) hleft hright
  refine ⟨?_, ?_, ht⟩
  · simp only [Fintype.card_fun, Fintype.card_bool] at hcard
    exact Nat.pow_right_injective (by omega) hcard
  · simp only [Fintype.card_fun, Fintype.card_bool] at hcard'
    exact Nat.pow_right_injective (by omega) hcard'

section PolynomialFactors
open MvPolynomial StateTensorPolynomial StateTensorFactors
variable [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

omit [DecidableEq I] in
/-- A unitary matrix has a nonzero Choi coefficient tensor. -/
theorem tensor_ne_zero_of_unitary (v : (I ⊕ O → Bool) → ℂ)
    (hl : (tensorMatrix v).conjTranspose * tensorMatrix v = 1) : v ≠ 0 := by
  intro hz
  have he := congrFun (congrFun hl (fun _ => false)) (fun _ => false)
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorMatrix, hz] at he

/-- Unitarity forbids every absent dehomogenized Choi port: an absent input
would give a zero column and an absent output a zero row. -/
theorem all_ports_mem_vars_of_unitary (v : (I ⊕ O → Bool) → ℂ)
    (hl : (tensorMatrix v).conjTranspose * tensorMatrix v = 1)
    (hr : tensorMatrix v * (tensorMatrix v).conjTranspose = 1) :
    ∀ p : I ⊕ O, p ∈ (tensorPolynomial v).vars := by
  intro p
  by_contra hp
  cases p with
  | inl i =>
    have hz : ∀ y, tensorMatrix v y (fun _ => true) = 0 := by
      intro y
      have he := absent_port_computational_zero v (Sum.inl i) hp (Sum.elim (fun _ => true) y)
      change tensorMatrix v y (fun _ => true) = 0 * _ at he
      simpa only [zero_mul] using he
    have he := congrFun (congrFun hl (fun _ => true)) (fun _ => true)
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hz] at he
  | inr o =>
    have hz : ∀ x, tensorMatrix v (fun _ => true) x = 0 := by
      intro x
      have he := absent_port_computational_zero v (Sum.inr o) hp (Sum.elim x (fun _ => true))
      change tensorMatrix v (fun _ => true) x = 0 * _ at he
      simpa only [zero_mul] using he
    have he := congrFun (congrFun hr (fun _ => true)) (fun _ => true)
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hz] at he

/-- Every actual polynomial divisor of a unitary Choi polynomial is balanced
between input and output ports. The required tensor bipartition is constructed
from the divisor, rather than supplied as an additional premise. -/
theorem polynomial_divisor_balanced (v : (I ⊕ O → Bool) → ℂ)
    (hl : (tensorMatrix v).conjTranspose * tensorMatrix v = 1)
    (hr : tensorMatrix v * (tensorMatrix v).conjTranspose = 1)
    (P : MvPolynomial (I ⊕ O) ℂ) (hP : P ∣ tensorPolynomial v) :
    Fintype.card (OutputPart (fun p => p ∈ P.vars)) =
      Fintype.card (InputPart (fun p => p ∈ P.vars)) := by
  obtain ⟨a, b, ha, hb, hv⟩ := factorsAcross_of_dvd v (tensor_ne_zero_of_unitary v hl) P hP
  exact (balanced_actual_tensor_factors (fun p => p ∈ P.vars) v a b hv hl hr).1

/-- Each actual polynomial divisor supplies a nonzero literal tensor factor
whose coefficient matrix has two scalar Gram identities and normalizes to a
unitary matrix. No tensor-decomposition premise is required. -/
theorem polynomial_divisor_normalized_factor (v : (I ⊕ O → Bool) → ℂ)
    (hl : (tensorMatrix v).conjTranspose * tensorMatrix v = 1)
    (hr : tensorMatrix v * (tensorMatrix v).conjTranspose = 1)
    (P : MvPolynomial (I ⊕ O) ℂ) (hP : P ∣ tensorPolynomial v) :
    ∃ (a : ({p // p ∈ P.vars} → Bool) → ℂ)
      (b : ({p // p ∉ P.vars} → Bool) → ℂ) (t : ℝ),
      a ≠ 0 ∧ b ≠ 0 ∧ 0 < t ∧
      (∀ z, v z = a (fun p => z p.val) * b (fun p => z p.val)) ∧
      (partMatrix (fun p => p ∈ P.vars) a).conjTranspose * partMatrix (fun p => p ∈ P.vars) a =
        (t : ℂ) • 1 ∧
      partMatrix (fun p => p ∈ P.vars) a * (partMatrix (fun p => p ∈ P.vars) a).conjTranspose =
        (t : ℂ) • 1 ∧
      let U := ((Real.sqrt t : ℂ)⁻¹) • partMatrix (fun p => p ∈ P.vars) a
      U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 := by
  obtain ⟨a, b, ha, hb, hv⟩ := factorsAcross_of_dvd v (tensor_ne_zero_of_unitary v hl) P hP
  obtain ⟨_, _, t, ht, hal, har, _, _⟩ :=
    balanced_actual_tensor_factors (fun p => p ∈ P.vars) v a b hv hl hr
  exact ⟨a, b, t, ha, hb, ht, hv, hal, har,
    TensorFactorBalance.normalize_grams (partMatrix (fun p => p ∈ P.vars) a) t ht hal har⟩

/-- Existence of actual irreducible Choi factors together with proven tensor
splittings, balanced port counts, and exhaustive ownership of all Choi ports. -/
theorem exists_balanced_irreducible_choi_factors (v : (I ⊕ O → Bool) → ℂ)
    (hl : (tensorMatrix v).conjTranspose * tensorMatrix v = 1)
    (hr : tensorMatrix v * (tensorMatrix v).conjTranspose = 1) :
    ∃ (n : ℕ) (u : ℂ) (f : Fin n → MvPolynomial (I ⊕ O) ℂ),
      u ≠ 0 ∧ tensorPolynomial v = C u * ∏ j, f j ∧
      (∀ j, Irreducible (f j)) ∧
      Pairwise (fun j k => Disjoint (f j).vars (f k).vars) ∧
      (∀ j, FactorsAcross v (f j).vars) ∧
      (∀ j, Fintype.card (OutputPart (fun p => p ∈ (f j).vars)) =
        Fintype.card (InputPart (fun p => p ∈ (f j).vars))) ∧
      ∀ p : I ⊕ O, ∃! j, p ∈ (f j).vars := by
  classical
  obtain ⟨n, u, f, hu, he, hirr, hma, hdis, hfact⟩ :=
    exists_disjoint_irreducible_tensor_factors v (tensor_ne_zero_of_unitary v hl)
  refine ⟨n, u, f, hu, he, hirr, hdis, hfact, ?_, ?_⟩
  · intro j
    obtain ⟨a, b, ha, hb, hv⟩ := hfact j
    exact (balanced_actual_tensor_factors (fun p => p ∈ (f j).vars) v a b hv hl hr).1
  · intro p
    apply MultiaffineFactors.existsUnique_factor_of_mem_vars u hu f (fun j => (hirr j).ne_zero)
    · rw [← he]
      exact tensorPolynomial_multiaffine v
    · rw [← he]
      exact all_ports_mem_vars_of_unitary v hl hr p

end PolynomialFactors
end AmplitudeNorm.ChoiTensorFactors
