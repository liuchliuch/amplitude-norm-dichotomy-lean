import AmplitudeNorm.ThreeWireControlRecoveryInvolution

/-! Explicit scalar-plus-local decomposition of the local Pauli subspace.
This is preparation for the native-entangler normalizer argument. -/
noncomputable section
namespace AmplitudeNorm.ThreeWireControlRecovery
open ConditionalHopping PauliCentralizer PauliAlgebra
variable {n : ℕ}

theorem atSite_zero (i : Fin n) : atSite i 0 = 0 := by
  ext y x
  simp [atSite, productMatrix_update_apply]

theorem atSite_add (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    atSite i (A+B) = atSite i A + atSite i B := by
  ext y x
  simp [atSite, productMatrix_update_apply, add_mul]

theorem atSite_complex_smul (i : Fin n) (c : ℂ) (A : Matrix Bool Bool ℂ) :
    atSite i (c • A) = c • atSite i A := by
  ext y x
  simp [atSite, productMatrix_update_apply, mul_assoc]

def localSumSpace (n : ℕ) : Submodule ℂ (QMatrix n) where
  carrier := {M | ∃ c : ℂ, ∃ A : Fin n → Matrix Bool Bool ℂ,
    (∀ i, Matrix.trace (A i) = 0) ∧ M = c • 1 + ∑ i, atSite i (A i)}
  zero_mem' := by
    refine ⟨0, fun _ => 0, ?_, ?_⟩
    · simp
    · simp [atSite_zero]
  add_mem' := by
    rintro M N ⟨c,A,hA,rfl⟩ ⟨d,B,hB,rfl⟩
    refine ⟨c+d, fun i => A i+B i, ?_, ?_⟩
    · intro i; simp [Matrix.trace_add, hA, hB]
    · simp only [add_smul, atSite_add, Finset.sum_add_distrib]
      abel
  smul_mem' := by
    rintro c M ⟨d,A,hA,rfl⟩
    refine ⟨c*d, fun i => c • A i, ?_, ?_⟩
    · intro i; simp [Matrix.trace_smul, hA]
    · simp only [smul_add, Finset.smul_sum, atSite_complex_smul, smul_smul]

theorem identity_mem_localSumSpace : (1 : QMatrix n) ∈ localSumSpace n := by
  refine ⟨1, fun _ => 0, ?_, ?_⟩ <;> simp [atSite_zero]

theorem atSite_mem_localSumSpace (i : Fin n) (A : Matrix Bool Bool ℂ)
    (ht : Matrix.trace A = 0) : atSite i A ∈ localSumSpace n := by
  classical
  refine ⟨0, Function.update (fun _ => 0) i A, ?_, ?_⟩
  · intro j
    by_cases hj : j = i <;> simp [hj, Function.update_of_ne, ht]
  · simp only [zero_smul, zero_add]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [Function.update_of_ne hji, atSite_zero]
    · simp

theorem tensorAxis_outside_support (a b : Bits n) (i : Fin n)
    (hi : i ∉ pauliSupport (a,b)) : tensorAxis a b i = 1 := by
  have hh : ¬ (a i = true ∨ b i = true) := by simpa [pauliSupport] using hi
  cases ha : a i <;> cases hb : b i <;> simp_all [tensorAxis]

theorem tensorAxis_trace_active (a b : Bits n) (i : Fin n)
    (hi : i ∈ pauliSupport (a,b)) : Matrix.trace (tensorAxis a b i) = 0 := by
  have hh : a i = true ∨ b i = true := (Finset.mem_filter.mp hi).2
  cases ha : a i <;> cases hb : b i <;>
    simp_all [tensorAxis, localX, localJ, z, lower, raise, Matrix.trace, Matrix.diag_apply,
      Fintype.sum_bool, Matrix.single_apply, Matrix.diagonal_apply]

/-- Every scalar or one-site Pauli belongs to the explicit scalar-plus-local
sum space, including the zero-wire case. -/
theorem local_pauli_mem_localSumSpace (p : Bits n × Bits n)
    (hs : (pauliSupport p).card ≤ 1) : X p.1 * Z p.2 ∈ localSumSpace n := by
  classical
  by_cases hempty : pauliSupport p = ∅
  · have ha : p.1 = fun _ => false := by
      funext i
      have h : i ∉ pauliSupport p := by rw [hempty]; simp
      have hh : ¬ (p.1 i = true ∨ p.2 i = true) := by simpa [pauliSupport] using h
      cases hi : p.1 i <;> simp_all
    have hb : p.2 = fun _ => false := by
      funext i
      have h : i ∉ pauliSupport p := by rw [hempty]; simp
      have hh : ¬ (p.1 i = true ∨ p.2 i = true) := by simpa [pauliSupport] using h
      cases hi : p.2 i <;> simp_all
    rw [ha, hb, X_zero, Z_zero, one_mul]
    exact identity_mem_localSumSpace
  · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hsupport : ∀ j ∈ pauliSupport p, j = i := by
      intro j hj
      exact (Finset.card_le_one.mp hs) j hj i hi
    have he : tensorAxis p.1 p.2 = Function.update (fun _ => 1) i (tensorAxis p.1 p.2 i) := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · rw [Function.update_of_ne hj]
        exact tensorAxis_outside_support p.1 p.2 j (fun h => hj (hsupport j h))
    have hlocal : productMatrix (tensorAxis p.1 p.2) ∈ localSumSpace n := by
      rw [he]
      exact atSite_mem_localSumSpace i _ (tensorAxis_trace_active p.1 p.2 i hi)
    rw [tensorAxis_product_XZ] at hlocal
    rcases sign_eq_one_or_neg_one p.2 p.1 with h | h
    · simpa only [h, one_smul] using hlocal
    · rw [h, neg_one_smul] at hlocal
      simpa only [neg_neg] using (localSumSpace n).neg_mem hlocal

/-- Membership in the Pauli-defined local space supplies actual unary matrix
summands and their zero traces; no decomposition is assumed. -/
theorem exists_local_sum {M : QMatrix n} (hM : M ∈ localPauliSpace n) :
    ∃ c : ℂ, ∃ A : Fin n → Matrix Bool Bool ℂ,
      (∀ i, Matrix.trace (A i) = 0) ∧ M = c • 1 + ∑ i, atSite i (A i) := by
  have hle : localPauliSpace n ≤ localSumSpace n := by
    apply Submodule.span_le.mpr
    rintro M ⟨p,hp,rfl⟩
    exact local_pauli_mem_localSumSpace p hp
  exact hle hM

end AmplitudeNorm.ThreeWireControlRecovery
