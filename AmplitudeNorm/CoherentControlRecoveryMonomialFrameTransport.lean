import AmplitudeNorm.CoherentControlRecoveryMonomialFrameDensity
import AmplitudeNorm.CompactAxisCovariance

/-! Semantic-frame conjugation of polynomial contraction witnesses. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CompactAxis MvPolynomial

 def polynomialSandwich {σ : Type*} (L R : TwoMatrix ℂ)
    (M : TwoMatrix (MvPolynomial σ ℂ)) : TwoMatrix (MvPolynomial σ ℂ) :=
    L.map C * M * R.map C

theorem eval_polynomialSandwich {σ : Type*} (L R : TwoMatrix ℂ)
    (M : TwoMatrix (MvPolynomial σ ℂ)) (x : σ → ℂ) :
    (fun i j => eval x (polynomialSandwich L R M i j)) =
      L * (M.map (eval x)) * R := by
  ext i j
  simp [polynomialSandwich, Matrix.mul_apply, map_sum, map_mul]

theorem det_polynomialSandwich {σ : Type*} (L R : TwoMatrix ℂ)
    (hLR : L*R=1) (M : TwoMatrix (MvPolynomial σ ℂ)) :
    (polynomialSandwich L R M).det = M.det := by
  have hdet : L.det * R.det = 1 := by simpa using congrArg Matrix.det hLR
  have hL : (L.map (C : ℂ →+* MvPolynomial σ ℂ)).det = C L.det := (C.map_det L).symm
  have hR : (R.map (C : ℂ →+* MvPolynomial σ ℂ)).det = C R.det := (C.map_det R).symm
  simp only [polynomialSandwich, Matrix.det_mul, hL, hR]
  calc
    C L.det * M.det * C R.det = (C L.det * C R.det) * M.det := by ring
    _ = M.det := by rw [← map_mul, hdet, map_one, one_mul]

/-- Generic inverses are tested in the original physical coordinates. The
orthonormal frame occurs only in the polynomial witness and final matrix
identity, never as a physically available gate. -/
theorem framed_polynomial_three_loci {σ : Type*} {G : Library}
    (M : TwoMatrix (MvPolynomial σ ℂ)) (L R : TwoMatrix ℂ) (hLR : L*R=1)
    (hmono : ∀ u : CoherentUnaryLieResume.UnaryMatrixˣ,
      u ∈ CoherentUnaryLieRecovery.physicalUnaryGroup G →
      Diagonal (L * (u : CoherentUnaryLieResume.UnaryMatrix) * R) ∨
      Antidiagonal (L * (u : CoherentUnaryLieResume.UnaryMatrix) * R))
    (hgen : M.det ≠ 0 → ∀ a b c d : Fin 2,
      polynomialSandwich L R M a b * polynomialSandwich L R M c d ≠ 0 →
      ∃ x : σ → ℂ,
        eval x (polynomialSandwich L R M a b * polynomialSandwich L R M c d) ≠ 0 ∧
        ∃ u : CoherentUnaryLieResume.UnaryMatrixˣ,
          u ∈ CoherentUnaryLieRecovery.physicalUnaryGroup G ∧
          (M.map (eval x)) = (u : CoherentUnaryLieResume.UnaryMatrix)) :
    ∀ x : σ → ℂ, InThreeLoci (L * (M.map (eval x)) * R) := by
  by_cases hd : M.det = 0
  · intro x
    left
    rw [← eval_polynomialSandwich]
    change ((polynomialSandwich L R M).map (eval x)).det = 0
    calc
      _ = eval x (polynomialSandwich L R M).det := ((eval x).map_det _).symm
      _ = 0 := by rw [det_polynomialSandwich L R hLR M, hd, map_zero]
  · have hp := polynomial_monomial_pattern_of_entry_tests (polynomialSandwich L R M) (by
      intro a b c d hn
      obtain ⟨x,hx,u,hu,he⟩ := hgen hd a b c d hn
      refine ⟨x,hx,?_⟩
      rw [eval_polynomialSandwich, he]
      exact hmono u hu)
    rcases hp with hs | hD | hA
    · exact (hd ((det_polynomialSandwich L R hLR M).symm.trans hs)).elim
    · intro x
      rw [← eval_polynomialSandwich]
      right; left
      exact ⟨by simp [hD.1], by simp [hD.2]⟩
    · intro x
      rw [← eval_polynomialSandwich]
      right; right
      exact ⟨by simp [hA.1], by simp [hA.2]⟩

/-- Literal all-boundary three-locus information in a semantic frame implies
product-permutation, with no available-frame or finite-grid premise. -/
theorem native_product_of_framed_three_loci {n : ℕ} (U : QMatrix n)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1)
    (V : Matrix Bool Bool ℂ) (hVl : V.conjTranspose * V = 1)
    (hVr : V * V.conjTranspose = 1)
    (hall : ∀ i j : Fin n, ∀ v : OtherMixedPorts i j → ℂ × ℂ,
      InThreeLoci (V.conjTranspose.submatrix finTwoEquiv finTwoEquiv *
        mixedContract U i j v * V.submatrix finTwoEquiv finTwoEquiv)) :
    LocalProductMatrices.IsLocalUnitaryPermutation U := by
  obtain ⟨hWl,hWr⟩ := inFrame_unitary U V hl hr hVl hVr
  apply local_unitary_permutation_of_inFrame U V hl hr hVr
  apply local_unitary_permutation_of_mixed_parities _ hWl hWr
  intro i j hij
  have hd := mixed_boundaryDet_ne_zero (inFrame U V) i j hij
  have hp := polynomial_matrix_fixed_pattern
    (boundaryMatrixPolynomial (mixedCoefficients (inFrame U V) i j)) (by
      intro x
      rw [eval_boundaryMatrixPolynomial]
      change InThreeLoci (mixedContract (inFrame U V) i j _)
      rw [mixedContract_inFrame]
      exact hall i j _)
  apply fixedPairParity_of_coefficient_pattern
  rcases hp with hs | hD | hA
  · exact (hd hs).elim
  · exact Or.inl ⟨coefficients_zero_of_boundaryPolynomial_zero _ hD.1,
      coefficients_zero_of_boundaryPolynomial_zero _ hD.2⟩
  · exact Or.inr ⟨coefficients_zero_of_boundaryPolynomial_zero _ hA.1,
      coefficients_zero_of_boundaryPolynomial_zero _ hA.2⟩

theorem polynomialSandwich_entry_weighted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Fin 2 → Fin 2 → (ι → Bool) → ℂ) (L R : TwoMatrix ℂ)
    (i : ι) (a b : Fin 2) :
    IsWeightedHomogeneous (CompactUnary.pairWeight i)
      (polynomialSandwich L R (boundaryMatrixPolynomial A) a b) 1 := by
  unfold polynomialSandwich
  simp only [Matrix.mul_apply, Matrix.map_apply]
  apply IsWeightedHomogeneous.sum
  intro k hk
  rw [mul_comm]
  apply IsWeightedHomogeneous.C_mul
  apply IsWeightedHomogeneous.sum
  intro l hl
  exact (CompactUnary.boundaryPolynomial_weighted (A l k) i).C_mul (L a l)

theorem polynomialSandwich_entry_product_degree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Fin 2 → Fin 2 → (ι → Bool) → ℂ) (L R : TwoMatrix ℂ) (a b c d : Fin 2) :
    ∀ m ∈ (polynomialSandwich L R (boundaryMatrixPolynomial A) a b *
      polynomialSandwich L R (boundaryMatrixPolynomial A) c d).support,
      ∀ i, m (i,false) + m (i,true) = 2 := by
  intro m hm i
  have h := (polynomialSandwich_entry_weighted A L R i a b).mul
    (polynomialSandwich_entry_weighted A L R i c d)
  simpa only [CompactUnary.pairWeight_apply] using h (mem_support_iff.mp hm)

/-- The generic inversion compiler only needs to preserve degree-two tests
on the ORIGINAL native contraction. This is sufficient to exclude every
orthonormal monomial frame of the actual reversible unary group. -/
theorem no_monomial_frame_of_native_generic_tests {G : Library} {n : ℕ}
    (U : QMatrix n) (hent : ¬ IsProductPreserving U)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1)
    (V : Matrix Bool Bool ℂ) (hVl : V.conjTranspose * V = 1)
    (hVr : V * V.conjTranspose = 1)
    (hgeneric : ∀ i j : Fin n,
      (boundaryMatrixPolynomial (mixedCoefficients U i j)).det ≠ 0 →
      ∀ P : MvPolynomial (OtherMixedPorts i j × Bool) ℂ,
        (∀ m ∈ P.support, ∀ p, m (p,false) + m (p,true) = 2) → P ≠ 0 →
      ∃ x : (OtherMixedPorts i j × Bool) → ℂ, eval x P ≠ 0 ∧
      ∃ u : CoherentUnaryLieResume.UnaryMatrixˣ,
        u ∈ CoherentUnaryLieRecovery.physicalUnaryGroup G ∧
        (boundaryMatrixPolynomial (mixedCoefficients U i j)).map (eval x) =
          (u : CoherentUnaryLieResume.UnaryMatrix)) :
    ¬ (∀ u : CoherentUnaryLieResume.UnaryMatrixˣ,
      u ∈ CoherentUnaryLieRecovery.physicalUnaryGroup G →
      Diagonal (V.conjTranspose.submatrix finTwoEquiv finTwoEquiv *
        (u : CoherentUnaryLieResume.UnaryMatrix) * V.submatrix finTwoEquiv finTwoEquiv) ∨
      Antidiagonal (V.conjTranspose.submatrix finTwoEquiv finTwoEquiv *
        (u : CoherentUnaryLieResume.UnaryMatrix) * V.submatrix finTwoEquiv finTwoEquiv)) := by
  intro hmono
  have hLR : V.conjTranspose.submatrix finTwoEquiv finTwoEquiv *
      V.submatrix finTwoEquiv finTwoEquiv = 1 := by
    rw [Matrix.submatrix_mul_equiv]
    simp [hVl]
  apply hent
  apply LocalProductMatrices.isProductPreserving_of_localUnitaryPermutation
  apply native_product_of_framed_three_loci U hl hr V hVl hVr
  intro i j v
  have h := framed_polynomial_three_loci
    (boundaryMatrixPolynomial (mixedCoefficients U i j))
    (V.conjTranspose.submatrix finTwoEquiv finTwoEquiv)
    (V.submatrix finTwoEquiv finTwoEquiv) hLR hmono (by
      intro hd a b c d hn
      exact hgeneric i j hd _
        (polynomialSandwich_entry_product_degree _ _ _ a b c d) hn)
    (fun p => if p.2 then (v p.1).2 else (v p.1).1)
  have he : (boundaryMatrixPolynomial (mixedCoefficients U i j)).map
      (eval (fun p => if p.2 then (v p.1).2 else (v p.1).1)) = mixedContract U i j v := by
    ext a b
    exact CompactUnary.eval_boundaryPolynomial _ v
  rwa [he] at h

end AmplitudeNorm.CoherentControlRecovery
