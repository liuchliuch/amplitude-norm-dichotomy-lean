import AmplitudeNorm.CompactAxisFrame
import AmplitudeNorm.CoherentUnaryLieRecoveryPhysical

/-! Algebraic dense-set version of monomial contraction rigidity.
The density premise is a nonzero-polynomial test on literal contractions.
It is not asserted here from physical generic inversion. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open MvPolynomial CompactAxis

/-- A dense set of monomial values forces one global polynomial support pattern.
No topology, choice of a point-dependent pattern, or four-point grid is needed. -/
theorem polynomial_monomial_pattern_of_dense_tests {σ : Type*}
    (M : TwoMatrix (MvPolynomial σ ℂ))
    (hdense : ∀ P : MvPolynomial σ ℂ, P ≠ 0 → ∃ x : σ → ℂ,
      eval x P ≠ 0 ∧ (Diagonal (fun i j => eval x (M i j)) ∨
        Antidiagonal (fun i j => eval x (M i j)))) :
    M.det = 0 ∨ (M 0 1 = 0 ∧ M 1 0 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0) := by
  have hz (i j k l : Fin 2)
      (h : ∀ N : TwoMatrix ℂ, Diagonal N ∨ Antidiagonal N → N i j * N k l = 0) :
      M i j * M k l = 0 := by
    by_contra hn
    obtain ⟨x,hx,hm⟩ := hdense (M i j * M k l) hn
    exact hx (by simpa only [map_mul] using h _ hm)
  have hab := hz 0 0 0 1 (by intro N h; rcases h with h | h; simp [h.1]; simp [h.1])
  have hcd := hz 1 0 1 1 (by intro N h; rcases h with h | h; simp [h.2]; simp [h.2])
  have hac := hz 0 0 1 0 (by intro N h; rcases h with h | h; simp [h.2]; simp [h.1])
  have hbd := hz 0 1 1 1 (by intro N h; rcases h with h | h; simp [h.1]; simp [h.2])
  simpa only [Matrix.det_fin_two] using fixed_pattern_of_four_products
    (M 0 0) (M 0 1) (M 1 0) (M 1 1)
    (by rw [mul_assoc, hab, mul_zero]) (by rw [mul_assoc, hcd, mul_zero])
    (by rw [mul_assoc, hac, mul_zero]) (by rw [mul_assoc, hbd, mul_zero])

/-- Only products of two entries need testing. These are homogeneous of degree
two in every boundary pair, unlike an arbitrary affine polynomial test. -/
theorem polynomial_monomial_pattern_of_entry_tests {σ : Type*}
    (M : TwoMatrix (MvPolynomial σ ℂ))
    (htest : ∀ i j k l : Fin 2, M i j * M k l ≠ 0 → ∃ x : σ → ℂ,
      eval x (M i j * M k l) ≠ 0 ∧ (Diagonal (fun i j => eval x (M i j)) ∨
        Antidiagonal (fun i j => eval x (M i j)))) :
    M.det = 0 ∨ (M 0 1 = 0 ∧ M 1 0 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0) := by
  have hz (i j k l : Fin 2)
      (h : ∀ N : TwoMatrix ℂ, Diagonal N ∨ Antidiagonal N → N i j * N k l = 0) :
      M i j * M k l = 0 := by
    by_contra hn
    obtain ⟨x,hx,hm⟩ := htest i j k l hn
    exact hx (by simpa only [map_mul] using h _ hm)
  have hab := hz 0 0 0 1 (by intro N h; rcases h with h | h; simp [h.1]; simp [h.1])
  have hcd := hz 1 0 1 1 (by intro N h; rcases h with h | h; simp [h.2]; simp [h.2])
  have hac := hz 0 0 1 0 (by intro N h; rcases h with h | h; simp [h.2]; simp [h.1])
  have hbd := hz 0 1 1 1 (by intro N h; rcases h with h | h; simp [h.1]; simp [h.2])
  simpa only [Matrix.det_fin_two] using fixed_pattern_of_four_products
    (M 0 0) (M 0 1) (M 1 0) (M 1 1)
    (by rw [mul_assoc, hab, mul_zero]) (by rw [mul_assoc, hcd, mul_zero])
    (by rw [mul_assoc, hac, mul_zero]) (by rw [mul_assoc, hbd, mul_zero])

/-- Dense tests of actual retained-pair contractions impose literal support
parities; the irreducible Choi factor theorem then proves product-permutation. -/
theorem native_product_of_dense_monomial_contractions {n : ℕ} (U : QMatrix n)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1)
    (hdense : ∀ i j : Fin n,
      (boundaryMatrixPolynomial (mixedCoefficients U i j)).det ≠ 0 →
      ∀ P : MvPolynomial (OtherMixedPorts i j × Bool) ℂ, P ≠ 0 →
      ∃ x : (OtherMixedPorts i j × Bool) → ℂ, eval x P ≠ 0 ∧
        (Diagonal (mixedContract U i j (fun p => (x (p,false), x (p,true)))) ∨
         Antidiagonal (mixedContract U i j (fun p => (x (p,false), x (p,true)))))) :
    LocalProductMatrices.IsLocalUnitaryPermutation U := by
  apply local_unitary_permutation_of_mixed_parities U hl hr
  intro i j hij
  have hd := mixed_boundaryDet_ne_zero U i j hij
  have hp := polynomial_monomial_pattern_of_dense_tests
    (boundaryMatrixPolynomial (mixedCoefficients U i j)) (by
      intro P hP
      obtain ⟨x,hx,hm⟩ := hdense i j hd P hP
      refine ⟨x,hx,?_⟩
      rw [eval_boundaryMatrixPolynomial]
      exact hm)
  apply fixedPairParity_of_coefficient_pattern
  rcases hp with hs | hD | hA
  · exact (hd hs).elim
  · exact Or.inl ⟨coefficients_zero_of_boundaryPolynomial_zero _ hD.1,
      coefficients_zero_of_boundaryPolynomial_zero _ hD.2⟩
  · exact Or.inr ⟨coefficients_zero_of_boundaryPolynomial_zero _ hA.1,
      coefficients_zero_of_boundaryPolynomial_zero _ hA.2⟩

theorem native_product_of_monomial_entry_tests {n : ℕ} (U : QMatrix n)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1)
    (hdense : ∀ i j : Fin n,
      (boundaryMatrixPolynomial (mixedCoefficients U i j)).det ≠ 0 →
      ∀ a b c d : Fin 2,
      boundaryMatrixPolynomial (mixedCoefficients U i j) a b *
        boundaryMatrixPolynomial (mixedCoefficients U i j) c d ≠ 0 →
      ∃ x : (OtherMixedPorts i j × Bool) → ℂ, eval x (boundaryMatrixPolynomial (mixedCoefficients U i j) a b *
        boundaryMatrixPolynomial (mixedCoefficients U i j) c d) ≠ 0 ∧
        (Diagonal (mixedContract U i j (fun p => (x (p,false), x (p,true)))) ∨
         Antidiagonal (mixedContract U i j (fun p => (x (p,false), x (p,true)))))) :
    LocalProductMatrices.IsLocalUnitaryPermutation U := by
  apply local_unitary_permutation_of_mixed_parities U hl hr
  intro i j hij
  have hd := mixed_boundaryDet_ne_zero U i j hij
  have hp := polynomial_monomial_pattern_of_entry_tests
    (boundaryMatrixPolynomial (mixedCoefficients U i j)) (by
      intro a b c d hP
      obtain ⟨x,hx,hm⟩ := hdense i j hd a b c d hP
      refine ⟨x,hx,?_⟩
      rw [eval_boundaryMatrixPolynomial]
      exact hm)
  apply fixedPairParity_of_coefficient_pattern
  rcases hp with hs | hD | hA
  · exact (hd hs).elim
  · exact Or.inl ⟨coefficients_zero_of_boundaryPolynomial_zero _ hD.1,
      coefficients_zero_of_boundaryPolynomial_zero _ hD.2⟩
  · exact Or.inr ⟨coefficients_zero_of_boundaryPolynomial_zero _ hA.1,
      coefficients_zero_of_boundaryPolynomial_zero _ hA.2⟩

/-- An actual reversible group constrained to an orthonormal monomial frame
contradicts an entangler once generic inversion supplies dense physical
contractions in that semantic frame. Group membership is membership in the
actual reversible physical closure, not in a generated replacement group.
The hypothesis `hgeneric` specifies the density property used here. -/
theorem no_monomial_frame_of_dense_physical_contractions {G : Library}
    {n : ℕ} (U : QMatrix n) (hent : ¬ IsProductPreserving U)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1)
    (V : Matrix Bool Bool ℂ) (hVl : V.conjTranspose * V = 1)
    (hVr : V * V.conjTranspose = 1)
    (hgeneric : ∀ i j : Fin n,
      (boundaryMatrixPolynomial (mixedCoefficients (inFrame U V) i j)).det ≠ 0 →
      ∀ P : MvPolynomial (OtherMixedPorts i j × Bool) ℂ, P ≠ 0 →
      ∃ x : (OtherMixedPorts i j × Bool) → ℂ, eval x P ≠ 0 ∧
      ∃ u : CoherentUnaryLieResume.UnaryMatrixˣ,
        u ∈ CoherentUnaryLieRecovery.physicalUnaryGroup G ∧
        mixedContract (inFrame U V) i j (fun p => (x (p,false), x (p,true))) =
          V.conjTranspose.submatrix finTwoEquiv finTwoEquiv *
            (u : CoherentUnaryLieResume.UnaryMatrix) * V.submatrix finTwoEquiv finTwoEquiv) :
    ¬ (∀ u : CoherentUnaryLieResume.UnaryMatrixˣ,
      u ∈ CoherentUnaryLieRecovery.physicalUnaryGroup G →
      Diagonal (V.conjTranspose.submatrix finTwoEquiv finTwoEquiv *
        (u : CoherentUnaryLieResume.UnaryMatrix) * V.submatrix finTwoEquiv finTwoEquiv) ∨
      Antidiagonal (V.conjTranspose.submatrix finTwoEquiv finTwoEquiv *
        (u : CoherentUnaryLieResume.UnaryMatrix) * V.submatrix finTwoEquiv finTwoEquiv)) := by
  intro hmono
  obtain ⟨hWl,hWr⟩ := inFrame_unitary U V hl hr hVl hVr
  have hp := native_product_of_dense_monomial_contractions (inFrame U V) hWl hWr (by
    intro i j hd P hP
    obtain ⟨x,hx,u,hu,he⟩ := hgeneric i j hd P hP
    exact ⟨x,hx,he ▸ hmono u hu⟩)
  exact hent (LocalProductMatrices.isProductPreserving_of_localUnitaryPermutation
    (local_unitary_permutation_of_inFrame U V hl hr hVr hp))

theorem no_monomial_frame_of_physical_entry_tests {G : Library}
    {n : ℕ} (U : QMatrix n) (hent : ¬ IsProductPreserving U)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1)
    (V : Matrix Bool Bool ℂ) (hVl : V.conjTranspose * V = 1)
    (hVr : V * V.conjTranspose = 1)
    (hgeneric : ∀ i j : Fin n,
      (boundaryMatrixPolynomial (mixedCoefficients (inFrame U V) i j)).det ≠ 0 →
      ∀ a b c d : Fin 2,
      boundaryMatrixPolynomial (mixedCoefficients (inFrame U V) i j) a b *
        boundaryMatrixPolynomial (mixedCoefficients (inFrame U V) i j) c d ≠ 0 →
      ∃ x : (OtherMixedPorts i j × Bool) → ℂ, eval x (boundaryMatrixPolynomial (mixedCoefficients (inFrame U V) i j) a b *
        boundaryMatrixPolynomial (mixedCoefficients (inFrame U V) i j) c d) ≠ 0 ∧
      ∃ u : CoherentUnaryLieResume.UnaryMatrixˣ,
        u ∈ CoherentUnaryLieRecovery.physicalUnaryGroup G ∧
        mixedContract (inFrame U V) i j (fun p => (x (p,false), x (p,true))) =
          V.conjTranspose.submatrix finTwoEquiv finTwoEquiv *
            (u : CoherentUnaryLieResume.UnaryMatrix) * V.submatrix finTwoEquiv finTwoEquiv) :
    ¬ (∀ u : CoherentUnaryLieResume.UnaryMatrixˣ,
      u ∈ CoherentUnaryLieRecovery.physicalUnaryGroup G →
      Diagonal (V.conjTranspose.submatrix finTwoEquiv finTwoEquiv *
        (u : CoherentUnaryLieResume.UnaryMatrix) * V.submatrix finTwoEquiv finTwoEquiv) ∨
      Antidiagonal (V.conjTranspose.submatrix finTwoEquiv finTwoEquiv *
        (u : CoherentUnaryLieResume.UnaryMatrix) * V.submatrix finTwoEquiv finTwoEquiv)) := by
  intro hmono
  obtain ⟨hWl,hWr⟩ := inFrame_unitary U V hl hr hVl hVr
  have hp := native_product_of_monomial_entry_tests (inFrame U V) hWl hWr (by
    intro i j hd a b c d hP
    obtain ⟨x,hx,u,hu,he⟩ := hgeneric i j hd a b c d hP
    exact ⟨x,hx,he ▸ hmono u hu⟩)
  exact hent (LocalProductMatrices.isProductPreserving_of_localUnitaryPermutation
    (local_unitary_permutation_of_inFrame U V hl hr hVr hp))

theorem boundary_entry_product_degree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Fin 2 → Fin 2 → (ι → Bool) → ℂ) (a b c d : Fin 2) :
    ∀ m ∈ (boundaryMatrixPolynomial A a b * boundaryMatrixPolynomial A c d).support,
      ∀ i, m (i,false) + m (i,true) = 2 := by
  intro m hm i
  have h : IsWeightedHomogeneous (CompactUnary.pairWeight i)
      (boundaryMatrixPolynomial A a b * boundaryMatrixPolynomial A c d) 2 :=
    (CompactUnary.boundaryPolynomial_weighted (A a b) i).mul
      (CompactUnary.boundaryPolynomial_weighted (A c d) i)
  rw [← CompactUnary.pairWeight_apply]
  exact h (mem_support_iff.mp hm)

end AmplitudeNorm.CoherentControlRecovery
