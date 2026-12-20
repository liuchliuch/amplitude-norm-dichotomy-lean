import AmplitudeNorm.SymbolicMinorSpecialization

/-! # The actual input/output permutation selected by Choi factors -/
namespace AmplitudeNorm.ProductPreserverPairing
open MvPolynomial ChoiInputSpecialization StateTensorPolynomial SymbolicMinorSpecialization

/-- Product-preserving unitaries have an actual finite polynomial
factorization indexed by the original input ports, with each factor supported
on that input and precisely its paired output under a genuine permutation. -/
theorem exists_paired_choi_factors {n : ℕ} (U : QMatrix n)
    (hU : IsProductPreserving U) (hl : U.conjTranspose * U = 1)
    (hr : U * U.conjTranspose = 1) :
    ∃ (p : Equiv.Perm (Fin n)) (c : ℂ) (f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ),
      c ≠ 0 ∧ tensorPolynomial (choiTensor U) = C c * ∏ i, f i ∧
      (∀ i, Irreducible (f i)) ∧
      ∀ i, (f i).vars = {Sum.inl (p i), Sum.inr i} := by
  classical
  obtain ⟨m, c, g, hc, hg, hirr, hdis, howns, hpairs⟩ :=
    product_preserver_factors_one_input_one_output U hU hl hr
  choose out hout hout_unique using fun k => (hpairs k).1
  choose inp hinp hinp_unique using fun k => (hpairs k).2
  have houtinj : Function.Injective out := by
    intro k l h
    exact (howns (Sum.inl (out k))).unique (hout k) (by simpa [h] using hout l)
  have hinpinj : Function.Injective inp := by
    intro k l h
    exact (howns (Sum.inr (inp k))).unique (hinp k) (by simpa [h] using hinp l)
  have houtsurj : Function.Surjective out := by
    intro i
    obtain ⟨k, hk, _⟩ := howns (Sum.inl i)
    exact ⟨k, (hout_unique k i hk).symm⟩
  have hinpsurj : Function.Surjective inp := by
    intro i
    obtain ⟨k, hk, _⟩ := howns (Sum.inr i)
    exact ⟨k, (hinp_unique k i hk).symm⟩
  let ei : Fin m ≃ Fin n := Equiv.ofBijective inp ⟨hinpinj, hinpsurj⟩
  let eo : Fin m ≃ Fin n := Equiv.ofBijective out ⟨houtinj, houtsurj⟩
  let p : Equiv.Perm (Fin n) := ei.symm.trans eo
  let f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ := fun i => g (ei.symm i)
  refine ⟨p, c, f, hc, ?_, fun i => hirr (ei.symm i), ?_⟩
  · rw [hg]
    congr 1
    exact (Equiv.prod_comp ei.symm g).symm
  · intro i
    ext port
    cases port with
    | inl o =>
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inl_ne_inr,
        or_false]
      change Sum.inl o ∈ (g (ei.symm i)).vars ↔ o = out (ei.symm i)
      exact ⟨hout_unique _ _, fun h => h ▸ hout (ei.symm i)⟩
    | inr j =>
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Sum.inr_ne_inl,
        false_or]
      have he : inp (ei.symm i) = i := ei.apply_symm_apply i
      change Sum.inr j ∈ (g (ei.symm i)).vars ↔ j = i
      constructor
      · intro h
        exact (hinp_unique (ei.symm i) j h).trans he
      · intro h
        subst j
        simpa only [he] using hinp (ei.symm i)

end AmplitudeNorm.ProductPreserverPairing
