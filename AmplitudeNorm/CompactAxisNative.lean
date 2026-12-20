import AmplitudeNorm.CompactAxisContraction
import AmplitudeNorm.CompactUnarySymbolicBoundary
import AmplitudeNorm.CompactBoundaryTransport

/-! Actual coefficient contractions at any retained output-input pair. The
unitary matrix may already be expressed in an arbitrary mathematical frame;
no availability of that frame as a gate is assumed. -/
noncomputable section
namespace AmplitudeNorm.CompactAxis
open ProjectiveGrid MvPolynomial StateTensorPolynomial ChoiInputSpecialization TensorFactorMinor
open RetainedVariableTransport

abbrev OtherMixedPorts {n : ℕ} (i j : Fin n) :=
  {p : Fin n ⊕ Fin n // p ≠ Sum.inl i ∧ p ≠ Sum.inr j}

def mixedTensor {n : ℕ} (U : QMatrix n) (i j : Fin n) :
    (Bool ⊕ OtherMixedPorts i j → Bool) → ℂ :=
  fun s => choiTensor U (s ∘ (retainedEquiv (Sum.inl i : Fin n ⊕ Fin n) (Sum.inr j) Sum.inl_ne_inr).symm)

def mixedCoefficients {n : ℕ} (U : QMatrix n) (i j : Fin n) :
    Fin 2 → Fin 2 → (OtherMixedPorts i j → Bool) → ℂ :=
  fun a b => CompactUnary.tensorSlices (mixedTensor U i j) (finTwoEquiv a) (finTwoEquiv b)

/-- Contract all other ports against independent homogeneous product weights,
retaining exactly output `i` and input `j`. -/
def mixedContract {n : ℕ} (U : QMatrix n) (i j : Fin n)
    (v : OtherMixedPorts i j → ℂ × ℂ) : TwoMatrix ℂ :=
  boundaryMatrix (mixedCoefficients U i j) v

theorem mixedTensor_polynomial {n : ℕ} (U : QMatrix n) (i j : Fin n) :
    tensorPolynomial (mixedTensor U i j) =
      rename (retainedEquiv (Sum.inl i : Fin n ⊕ Fin n) (Sum.inr j) Sum.inl_ne_inr).symm
        (tensorPolynomial (choiTensor U)) :=
  CompactBoundary.tensorPolynomial_equiv
    (retainedEquiv (Sum.inl i : Fin n ⊕ Fin n) (Sum.inr j) Sum.inl_ne_inr) (choiTensor U)

theorem mixed_boundaryDet_ne_zero {n : ℕ} (U : QMatrix n) (i j : Fin n)
    (h : symbolicMinor (Sum.inl i : Fin n ⊕ Fin n) (Sum.inr j) Sum.inl_ne_inr
      (tensorPolynomial (choiTensor U)) ≠ 0) :
    (boundaryMatrixPolynomial (mixedCoefficients U i j)).det ≠ 0 := by
  have hs : symbolicDet (tensorPolynomial (mixedTensor U i j)) ≠ 0 := by
    rw [mixedTensor_polynomial]
    exact h
  have hb := CompactUnary.boundaryDet_ne_zero_of_symbolicDet (mixedTensor U i j) hs
  simpa [boundaryMatrixPolynomial, mixedCoefficients, CompactUnary.boundaryDet,
    Matrix.det_fin_two, finTwoEquiv] using hb

/-- The coefficients of the retained-pair tensor are literally the original
native matrix entries, not a surrogate tensor or an assumed factorization. -/
theorem mixedCoefficients_recover {n : ℕ} (U : QMatrix n) (i j : Fin n) (y x : Bits n) :
    mixedCoefficients U i j (finTwoEquiv.symm (y i)) (finTwoEquiv.symm (x j))
      (fun p => Sum.elim y x p.val) = U y x := by
  have he : (Sum.elim (CompactUnary.retainedBits (y i) (x j))
      (fun p : OtherMixedPorts i j => Sum.elim y x p.val)) ∘
      (retainedEquiv (Sum.inl i : Fin n ⊕ Fin n) (Sum.inr j) Sum.inl_ne_inr).symm = Sum.elim y x := by
    funext p
    obtain ⟨q,rfl⟩ := (retainedEquiv (Sum.inl i : Fin n ⊕ Fin n) (Sum.inr j) Sum.inl_ne_inr).surjective p
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    cases q with
    | inl b => cases b <;> rfl
    | inr q => rfl
  simp only [mixedCoefficients, CompactUnary.tensorSlices, Equiv.apply_symm_apply,
    mixedTensor, he]
  rfl

theorem fixedPairParity_of_coefficient_pattern {n : ℕ} (U : QMatrix n) (i j : Fin n)
    (h : ((∀ b, mixedCoefficients U i j 0 1 b = 0) ∧
          (∀ b, mixedCoefficients U i j 1 0 b = 0)) ∨
        ((∀ b, mixedCoefficients U i j 0 0 b = 0) ∧
          (∀ b, mixedCoefficients U i j 1 1 b = 0))) : FixedPairParity U i j := by
  rcases h with h | h
  · left
    intro y x hne
    have he := mixedCoefficients_recover U i j y x
    cases hy : y i <;> cases hx : x j
    · rfl
    · apply False.elim
      apply hne
      rw [hy,hx] at he
      exact he.symm.trans (h.1 _)
    · apply False.elim
      apply hne
      rw [hy,hx] at he
      exact he.symm.trans (h.2 _)
    · rfl
  · right
    intro y x hne heq
    have he := mixedCoefficients_recover U i j y x
    cases hy : y i <;> cases hx : x j
    · apply hne
      rw [hy,hx] at he
      exact he.symm.trans (h.1 _)
    · simp [hy,hx] at heq
    · simp [hy,hx] at heq
    · apply hne
      rw [hy,hx] at he
      exact he.symm.trans (h.2 _)

/-- Monomial contraction rigidity for a literal native unitary in any fixed
mathematical coordinate frame. Every boundary has exactly four nonharmonic
available representatives; the conclusion is actual product-permutation. -/
theorem local_unitary_permutation_of_nonharmonic_contractions {n : ℕ} (U : QMatrix n)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1)
    (E : ∀ i j : Fin n, OtherMixedPorts i j → Fin 4 → ℂ × ℂ)
    (hd : ∀ i j p a b, a ≠ b → DistinctRays (E i j p a) (E i j p b))
    (hnh : ∀ i j p, ¬ ProjectivelyHarmonic (E i j p))
    (hg : ∀ i j (f : OtherMixedPorts i j → Fin 4),
      InThreeLoci (mixedContract U i j (fun p => E i j p (f p)))) :
    LocalProductMatrices.IsLocalUnitaryPermutation U := by
  apply local_unitary_permutation_of_mixed_parities U hl hr
  intro i j hij
  apply fixedPairParity_of_coefficient_pattern
  exact coefficient_pattern_of_nonharmonic_grid (mixedCoefficients U i j) (E i j)
    (hd i j) (hnh i j) (hg i j) (mixed_boundaryDet_ne_zero U i j hij)

end AmplitudeNorm.CompactAxis
