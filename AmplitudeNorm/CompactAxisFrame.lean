import AmplitudeNorm.CompactAxisNative

/-! A common unary frame is only a mathematical coordinate change. The
frame need not belong to the gate library or be physically implementable. -/
noncomputable section
namespace AmplitudeNorm.CompactAxis
open ProjectiveGrid

/-- Literal tensor power of a unary coordinate matrix. -/
def tensorFrame (V : Matrix Bool Bool ℂ) (n : ℕ) : QMatrix n :=
  fun y x => ∏ i, V (y i) (x i)

theorem tensorFrame_mul (V W : Matrix Bool Bool ℂ) (n : ℕ) :
    tensorFrame (V * W) n = tensorFrame V n * tensorFrame W n := by
  classical
  ext y x
  simp only [tensorFrame, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z hz
  exact Finset.prod_mul_distrib

theorem tensorFrame_conjTranspose (V : Matrix Bool Bool ℂ) (n : ℕ) :
    tensorFrame V.conjTranspose n = (tensorFrame V n).conjTranspose := by
  ext y x
  simp [tensorFrame, Matrix.conjTranspose_apply]

theorem tensorFrame_one (n : ℕ) : tensorFrame (1 : Matrix Bool Bool ℂ) n = 1 := by
  classical
  ext y x
  simp only [tensorFrame, Matrix.one_apply]
  by_cases he : y = x
  · subst x
    simp
  · rw [ite_eq_right he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem tensorFrame_unitary (V : Matrix Bool Bool ℂ)
    (hl : V.conjTranspose * V = 1) (hr : V * V.conjTranspose = 1) (n : ℕ) :
    (tensorFrame V n).conjTranspose * tensorFrame V n = 1 ∧
      tensorFrame V n * (tensorFrame V n).conjTranspose = 1 := by
  constructor
  · rw [← tensorFrame_conjTranspose, ← tensorFrame_mul, hl, tensorFrame_one]
  · rw [← tensorFrame_conjTranspose, ← tensorFrame_mul, hr, tensorFrame_one]

/-- Express a native matrix in one common unary frame on every wire. -/
def inFrame {n : ℕ} (U : QMatrix n) (V : Matrix Bool Bool ℂ) : QMatrix n :=
  (tensorFrame V n).conjTranspose * U * tensorFrame V n

theorem inFrame_unitary {n : ℕ} (U : QMatrix n) (V : Matrix Bool Bool ℂ)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1)
    (hVl : V.conjTranspose * V = 1) (hVr : V * V.conjTranspose = 1) :
    (inFrame U V).conjTranspose * inFrame U V = 1 ∧
      inFrame U V * (inFrame U V).conjTranspose = 1 := by
  obtain ⟨hFl,hFr⟩ := tensorFrame_unitary V hVl hVr n
  constructor
  · simp only [inFrame, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = (tensorFrame V n).conjTranspose * U.conjTranspose *
          (tensorFrame V n * (tensorFrame V n).conjTranspose) * U * tensorFrame V n := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hFr, Matrix.mul_one, Matrix.mul_assoc (tensorFrame V n).conjTranspose U.conjTranspose U, hl, Matrix.mul_one, hFl]
  · simp only [inFrame, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = (tensorFrame V n).conjTranspose * U *
          (tensorFrame V n * (tensorFrame V n).conjTranspose) * U.conjTranspose * tensorFrame V n := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hFr, Matrix.mul_one, Matrix.mul_assoc (tensorFrame V n).conjTranspose U U.conjTranspose, hr, Matrix.mul_one, hFl]

theorem unframe {n : ℕ} (U : QMatrix n) (V : Matrix Bool Bool ℂ)
    (hVr : V * V.conjTranspose = 1) :
    tensorFrame V n * inFrame U V * (tensorFrame V n).conjTranspose = U := by
  have hF : tensorFrame V n * (tensorFrame V n).conjTranspose = 1 := by
    rw [← tensorFrame_conjTranspose, ← tensorFrame_mul, hVr, tensorFrame_one]
  calc
    _ = (tensorFrame V n * (tensorFrame V n).conjTranspose) * U *
        (tensorFrame V n * (tensorFrame V n).conjTranspose) := by
      simp only [inFrame, Matrix.mul_assoc]
    _ = U := by rw [hF, Matrix.one_mul, Matrix.mul_one]

theorem productPreserving_mul {n : ℕ} (A B : QMatrix n)
    (hA : IsProductPreserving A) (hB : IsProductPreserving B) : IsProductPreserving (A * B) := by
  intro v hv hn
  rw [← Matrix.mulVec_mulVec]
  exact ProductPreserverBasics.preserves_all_product_vectors A hA _ (hB v hv hn)

theorem tensorFrame_productPreserving (V : Matrix Bool Bool ℂ) (n : ℕ) :
    IsProductPreserving (tensorFrame V n) := by
  apply LocalProductMatrices.local_product_preserves_product _ (Equiv.refl _) 1 (fun _ => V)
  intro y x
  simp [tensorFrame]

/-- Product-permutation is unchanged by the common mathematical frame. -/
theorem local_unitary_permutation_of_inFrame {n : ℕ} (U : QMatrix n) (V : Matrix Bool Bool ℂ)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1)
    (hVr : V * V.conjTranspose = 1)
    (h : LocalProductMatrices.IsLocalUnitaryPermutation (inFrame U V)) :
    LocalProductMatrices.IsLocalUnitaryPermutation U := by
  apply (isProductPreserving_iff_localUnitaryPermutation U hl hr).mp
  rw [← unframe U V hVr]
  apply productPreserving_mul
  · exact productPreserving_mul _ _ (tensorFrame_productPreserving V n)
      (LocalProductMatrices.isProductPreserving_of_localUnitaryPermutation h)
  · rw [← tensorFrame_conjTranspose]
    exact tensorFrame_productPreserving _ _

/-- The common-frame monomial contraction theorem. This assumes only the
stated tests on literal coefficient contractions expressed in frame `V`;
there is deliberately no physical availability assumption on `V`. -/
theorem native_product_permutation_of_common_frame_grid {n : ℕ}
    (U : QMatrix n) (V : Matrix Bool Bool ℂ)
    (hl : U.conjTranspose * U = 1) (hr : U * U.conjTranspose = 1)
    (hVl : V.conjTranspose * V = 1) (hVr : V * V.conjTranspose = 1)
    (E : ∀ i j : Fin n, OtherMixedPorts i j → Fin 4 → ℂ × ℂ)
    (hd : ∀ i j p a b, a ≠ b → DistinctRays (E i j p a) (E i j p b))
    (hnh : ∀ i j p, ¬ ProjectivelyHarmonic (E i j p))
    (hg : ∀ i j (f : OtherMixedPorts i j → Fin 4),
      InThreeLoci (mixedContract (inFrame U V) i j (fun p => E i j p (f p)))) :
    LocalProductMatrices.IsLocalUnitaryPermutation U := by
  obtain ⟨hWl,hWr⟩ := inFrame_unitary U V hl hr hVl hVr
  exact local_unitary_permutation_of_inFrame U V hl hr hVr
    (local_unitary_permutation_of_nonharmonic_contractions (inFrame U V) hWl hWr E hd hnh hg)

end AmplitudeNorm.CompactAxis
