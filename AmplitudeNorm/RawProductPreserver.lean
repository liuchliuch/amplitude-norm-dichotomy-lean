import AmplitudeNorm.ProductPreserverPairing
import AmplitudeNorm.LocalProductPolynomial

namespace AmplitudeNorm.RawProductPreserver
open MvPolynomial StateTensorPolynomial ChoiInputSpecialization ProductPreserverPairing
open LocalProductPolynomial BinaryCoefficients

noncomputable def pairEmbedding {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    Bool ↪ Fin n ⊕ Fin n where
  toFun b := if b then Sum.inr i else Sum.inl (p i)
  inj' := by intro b c h; cases b <;> cases c <;> simp_all

/-- The matrix entries of the two-variable coefficient polynomial. -/
noncomputable def coefficientUnary (q : MvPolynomial Bool ℂ) : Matrix Bool Bool ℂ :=
  fun y x => if y then (if x then d q else b q) else (if x then c q else a q)

theorem pairPolynomial_of_rename {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n)
    (q : MvPolynomial Bool ℂ) (hq : MultiaffineFactors.IsMultiaffine q) :
    pairPolynomial p i (coefficientUnary q) = rename (pairEmbedding p i) q := by
  conv_rhs => rw [reconstruction q hq]
  simp only [pairPolynomial, coefficientUnary, map_add, map_mul, rename_C, rename_X]
  rfl

/-- The forward structural classification with literal unary matrices: an
actual product-preserving unitary is a global scalar times a wire-permuted
product of unary matrices. Unitary normalization of these matrices is a
separate algebraic step, not a preservation premise. -/
theorem exists_raw_local_product {n : ℕ} (U : QMatrix n) (hU : IsProductPreserving U)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1) :
    ∃ (p : Equiv.Perm (Fin n)) (c : ℂ) (A : Fin n → Matrix Bool Bool ℂ),
      c ≠ 0 ∧ ∀ y x, U y x = c * ∏ i, A i (y (p i)) (x i) := by
  classical
  obtain ⟨p, c, f, hc, hp, hirr, hvars⟩ := exists_paired_choi_factors U hU hl hr
  have hfa : ∀ i, MultiaffineFactors.IsMultiaffine (f i) := by
    apply MultiaffineFactors.factors_multiaffine c hc f (fun i => (hirr i).ne_zero)
    rw [← hp]
    exact tensorPolynomial_multiaffine _
  have hex : ∀ i, ∃ q : MvPolynomial Bool ℂ, rename (pairEmbedding p i) q = f i := by
    intro i
    apply exists_rename_eq_of_vars_subset_range _ _ (pairEmbedding p i).injective
    intro k hk
    rw [hvars i] at hk
    rcases Finset.mem_insert.mp hk with h | h
    · subst k
      exact ⟨false, rfl⟩
    · have h := Finset.mem_singleton.mp h
      subst k
      exact ⟨true, rfl⟩
  choose q hq using hex
  have hqa : ∀ i, MultiaffineFactors.IsMultiaffine (q i) := by
    intro i b
    have hd := degreeOf_rename_of_injective (p := q i) (pairEmbedding p i).injective b
    rw [hq i] at hd
    rw [← hd]
    exact hfa i _
  refine ⟨p, c, fun i => coefficientUnary (q i), hc, ?_⟩
  have he : tensorPolynomial (choiTensor U) =
      tensorPolynomial (choiTensor (localProductMatrix p c (fun i => coefficientUnary (q i)))) := by
    rw [hp, choi_localProduct_polynomial]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [pairPolynomial_of_rename p i (q i) (hqa i), hq i]
  have hv := tensorPolynomial_injective he
  intro y x
  exact congrFun hv (Sum.elim y x)

end AmplitudeNorm.RawProductPreserver
