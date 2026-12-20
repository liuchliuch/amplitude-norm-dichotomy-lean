import AmplitudeNorm.MultiaffineFactors
import AmplitudeNorm.RetainedVariableTransport
import Mathlib.Logic.Equiv.Set

/-! # Polynomial factors are actual coefficient-tensor factors
These are coefficient identities, not evaluations at generic points. In
particular they retain every absent variable as a computational |0> factor.
-/
namespace AmplitudeNorm.PolynomialTensorFactors
open MvPolynomial
open MultiaffineFactors
variable {K A B ι : Type*} [Field K]

/-- Exact coefficient factorization for two disjoint groups of variables. -/
theorem coeff_rename_product (P : MvPolynomial A K) (Q : MvPolynomial B K)
    (a : A →₀ ℕ) (b : B →₀ ℕ) :
    (rename Sum.inl P * rename Sum.inr Q).coeff (a.sumElim b) = P.coeff a * Q.coeff b := by
  rw [← RetainedVariableTransport.coeff_coeff_sumAlgEquiv]
  rw [map_mul]
  have hl : sumAlgEquiv K A B (rename Sum.inl P) = map C P :=
    DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl K A B) P
  have hr : sumAlgEquiv K A B (rename Sum.inr Q) = C Q :=
    DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr K A B) Q
  rw [hl, hr]
  rw [mul_comm, coeff_C_mul, coeff_map, mul_comm, coeff_C_mul]

/-- Boolean exponent encoding respects partition into two coordinate groups. -/
theorem booleanExponent_sum [Fintype A] [Fintype B] (x : A ⊕ B → Bool) :
    booleanExponent x = (booleanExponent (x ∘ Sum.inl)).sumElim
      (booleanExponent (x ∘ Sum.inr)) := by
  ext i
  cases i <;> simp [booleanExponent]

/-- The coefficient tensor of a disjoint-variable product is the literal
product of its two coefficient tensors. -/
theorem boolean_coeff_rename_product [Fintype A] [Fintype B]
    (P : MvPolynomial A K) (Q : MvPolynomial B K) (x : A ⊕ B → Bool) :
    (rename Sum.inl P * rename Sum.inr Q).coeff (booleanExponent x) =
      P.coeff (booleanExponent (x ∘ Sum.inl)) * Q.coeff (booleanExponent (x ∘ Sum.inr)) := by
  rw [booleanExponent_sum, coeff_rename_product]

theorem booleanExponent_map_equiv [Fintype A] [Fintype B]
    (e : A ≃ B) (x : B → Bool) :
    (booleanExponent (x ∘ e)).mapDomain e = booleanExponent x := by
  ext i
  simp [Finsupp.mapDomain_equiv_apply, booleanExponent]

/-- Renaming actual tensor ports reindexes coefficient amplitudes exactly. -/
theorem boolean_coeff_rename_equiv [Fintype A] [Fintype B]
    (e : A ≃ B) (P : MvPolynomial A K) (x : B → Bool) :
    (rename e P).coeff (booleanExponent x) = P.coeff (booleanExponent (x ∘ e)) := by
  rw [← booleanExponent_map_equiv e x, coeff_rename_mapDomain e e.injective]

/-- A general port permutation does not alter the actual two-factor tensor identity. -/
theorem boolean_coeff_partitioned_product [Fintype A] [Fintype B] [Fintype ι]
    (e : A ⊕ B ≃ ι) (P : MvPolynomial A K) (Q : MvPolynomial B K) (x : ι → Bool) :
    (rename e (rename Sum.inl P * rename Sum.inr Q)).coeff (booleanExponent x) =
      P.coeff (booleanExponent (x ∘ e ∘ Sum.inl)) *
      Q.coeff (booleanExponent (x ∘ e ∘ Sum.inr)) := by
  rw [boolean_coeff_rename_equiv, boolean_coeff_rename_product]
  rfl

/-- Disjoint variable support yields actual tensor factors on a complete
partition of the original ports. The complement includes absent variables. -/
theorem disjoint_product_tensor_factors [Fintype ι] [DecidableEq ι]
    (P Q : MvPolynomial ι K) (hd : Disjoint P.vars Q.vars) :
    ∃ (p : MvPolynomial {i : ι // i ∈ P.vars} K)
      (q : MvPolynomial {i : ι // i ∉ P.vars} K),
      rename Subtype.val p = P ∧ rename Subtype.val q = Q ∧
      ∀ x : ι → Bool, (P * Q).coeff (booleanExponent x) =
        p.coeff (booleanExponent (fun i => x i.val)) *
        q.coeff (booleanExponent (fun i => x i.val)) := by
  classical
  obtain ⟨p, hp⟩ := MvPolynomial.exists_rename_coe_vars_eq P
  obtain ⟨q, hq⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range Q
    (fun i : {i : ι // i ∉ P.vars} => i.val) Subtype.val_injective (by
      intro i hi
      refine ⟨⟨i, ?_⟩, rfl⟩
      intro h
      exact Finset.disjoint_left.mp hd h hi)
  refine ⟨p, q, hp, hq, ?_⟩
  intro x
  let e := Equiv.Set.sumCompl (↑P.vars : Set ι)
  have he : rename e (rename Sum.inl p * rename Sum.inr q) = P * Q := by
    rw [map_mul, rename_rename, rename_rename]
    change rename Subtype.val p * rename Subtype.val q = P * Q
    rw [hp, hq]
  rw [← he, boolean_coeff_partitioned_product]
  rfl

/-- Every actual factorization of a nonzero multiaffine polynomial produces
an actual bipartition of its Boolean coefficient tensor. -/
theorem multiaffine_product_tensor_factors [Fintype ι] [DecidableEq ι]
    (P Q : MvPolynomial ι K) (hn : P * Q ≠ 0) (ha : IsMultiaffine (P * Q)) :
    ∃ (p : MvPolynomial {i : ι // i ∈ P.vars} K)
      (q : MvPolynomial {i : ι // i ∉ P.vars} K),
      rename Subtype.val p = P ∧ rename Subtype.val q = Q ∧
      ∀ x : ι → Bool, (P * Q).coeff (booleanExponent x) =
        p.coeff (booleanExponent (fun i => x i.val)) *
        q.coeff (booleanExponent (fun i => x i.val)) :=
  disjoint_product_tensor_factors P Q (disjoint_vars_of_mul_multiaffine hn ha)

end AmplitudeNorm.PolynomialTensorFactors
