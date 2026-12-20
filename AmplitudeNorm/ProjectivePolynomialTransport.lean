import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic
/-! Exact coefficient reconstruction and evaluation transport for polynomials homogeneous
in each pair of variables. -/

noncomputable section
namespace AmplitudeNorm.ProjectivePolynomialTransport
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring K]
def pairedExponent (d : ι → ℕ) (e : ∀ i, Fin (d i + 1)) : (ι × Bool) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x => if x.2 then (e x.1).val else d x.1 - (e x.1).val
def pairedCoefficients (d : ι → ℕ) (P : MvPolynomial (ι × Bool) K)
    (e : ∀ i, Fin (d i + 1)) : K := P.coeff (pairedExponent d e)
omit [DecidableEq ι] in
@[simp] theorem pairedExponent_false (d : ι → ℕ) (e : ∀ i, Fin (d i + 1)) (i : ι) :
    pairedExponent d e (i, false) = d i - (e i).val := by simp [pairedExponent]
omit [DecidableEq ι] in
@[simp] theorem pairedExponent_true (d : ι → ℕ) (e : ∀ i, Fin (d i + 1)) (i : ι) :
    pairedExponent d e (i, true) = (e i).val := by simp [pairedExponent]
omit [DecidableEq ι] in
theorem pairedExponent_injective (d : ι → ℕ) : Function.Injective (pairedExponent d) := by
  intro e f h
  funext i
  apply Fin.ext
  simpa using congrArg (fun a => a (i, true)) h
 omit [DecidableEq ι] in
 theorem exponent_exists (d : ι → ℕ) (a : (ι × Bool) →₀ ℕ)
    (h : ∀ i, a (i,false) + a (i,true) = d i) :
    ∃ e : ∀ i, Fin (d i + 1), pairedExponent d e = a := by
  let e : ∀ i, Fin (d i + 1) := fun i => ⟨a (i,true), by have := h i; omega⟩
  refine ⟨e, ?_⟩
  ext ⟨i,b⟩
  cases b <;> simp only [pairedExponent_false, pairedExponent_true]
  · change d i - a (i,true) = a (i,false)
    have := h i
    omega
  · rfl
 theorem eq_zero_of_pairedCoefficients_eq_zero (d : ι → ℕ) (P : MvPolynomial (ι × Bool) K)
    (h : ∀ a ∈ P.support, ∀ i, a (i,false) + a (i,true) = d i)
    (hc : ∀ e, pairedCoefficients d P e = 0) : P = 0 := by
  ext a
  by_cases ha : a ∈ P.support
  · obtain ⟨e, rfl⟩ := exponent_exists d a (h a ha)
    simpa [pairedCoefficients] using hc e
  · simpa using (MvPolynomial.notMem_support_iff.mp ha)
theorem reconstruction (d : ι → ℕ) (P : MvPolynomial (ι × Bool) K)
    (h : ∀ a ∈ P.support, ∀ i, a (i,false) + a (i,true) = d i) :
    P = ∑ e, MvPolynomial.monomial (pairedExponent d e) (pairedCoefficients d P e) := by
  classical
  ext a
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases ha : ∃ e, pairedExponent d e = a
  · obtain ⟨e, rfl⟩ := ha
    simp [pairedExponent_injective d |>.eq_iff, pairedCoefficients]
  · have hz : P.coeff a = 0 := by
      apply MvPolynomial.notMem_support_iff.mp
      intro hm
      exact ha (exponent_exists d a (h a hm))
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro e he
    simp [show pairedExponent d e ≠ a from fun hh => ha ⟨e, hh⟩]
theorem eval_transport (d : ι → ℕ) (P : MvPolynomial (ι × Bool) K)
    (h : ∀ a ∈ P.support, ∀ i, a (i,false) + a (i,true) = d i)
    (v : ι → K × K) :
    MvPolynomial.eval (fun x => if x.2 then (v x.1).2 else (v x.1).1) P =
      ∑ e, pairedCoefficients d P e * ∏ i, (v i).1 ^ (d i - (e i).val) * (v i).2 ^ (e i).val := by
  classical
  conv_lhs => rw [reconstruction d P h]
  rw [MvPolynomial.eval_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  congr 1
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i hi
  simp [mul_comm]
end AmplitudeNorm.ProjectivePolynomialTransport
