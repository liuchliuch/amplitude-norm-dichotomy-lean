import AmplitudeNorm.CompactRecoveryActualNonharmonic
import AmplitudeNorm.CompactRecoveryMixedAvailability
import AmplitudeNorm.CompactRecoveryWeightTransport

/-! Common monomial coordinates force every actual unitary map to preserve
product states. All boundary tests below are literal actual contractions. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactUnary CompactAxis ProjectiveGrid Matrix

theorem framePortMatrix_unitary {n : ℕ} (V : Matrix Bool Bool ℂ)
    (hVl : V.conjTranspose*V=1) (hVr : V*V.conjTranspose=1) (p : Fin n ⊕ Fin n) :
    (framePortMatrix V p).conjTranspose * framePortMatrix V p = 1 := by
  cases p with
  | inl k => simpa only [framePortMatrix, Sum.elim_inl, conjTranspose_conjTranspose] using hVr
  | inr k =>
    simpa only [framePortMatrix, Sum.elim_inr, transpose_mul, transpose_one,
      conjTranspose_transpose, transpose_conjTranspose] using congrArg Matrix.transpose hVr

theorem actual_unitary_product_of_common_frame {G : Library}
    (hG : ¬ G.HasUnaryFilter) (hcoh : (DaggerLibrary.library G).HasForwardCoherence)
    (hno : ¬ HasBlochOctahedron (DaggerLibrary.library G))
    (V : Matrix Bool Bool ℂ) (hVl : V.conjTranspose*V=1) (hVr : V*V.conjTranspose=1)
    (hframe : ∀ S : Gadget (DaggerLibrary.library G) 1 1, S.matrix.det ≠ 0 →
      Diagonal (V.conjTranspose.submatrix finTwoEquiv finTwoEquiv * finUnary S.matrix *
        V.submatrix finTwoEquiv finTwoEquiv) ∨
      Antidiagonal (V.conjTranspose.submatrix finTwoEquiv finTwoEquiv * finUnary S.matrix *
        V.submatrix finTwoEquiv finTwoEquiv))
    {n : ℕ} (T : Gadget (DaggerLibrary.library G) n n)
    (hl : T.matrix.conjTranspose*T.matrix=1) (hr : T.matrix*T.matrix.conjTranspose=1) :
    LocalProductMatrices.IsLocalUnitaryPermutation T.matrix := by
  obtain ⟨R,hR,hd,hn⟩ := exists_actual_nonharmonic_grid hG hcoh hno
  let W (i j : Fin n) (p : OtherMixedPorts i j) (k : Fin 4) :=
    actualMixedWeight (fun _ => R k) p
  have hWd (i j : Fin n) (p : OtherMixedPorts i j) (a b : Fin 4) (hab : a ≠ b) :
      DistinctRays (W i j p a) (W i j p b) := by
    rcases p with ⟨p,hp⟩
    cases p with
    | inl k => exact distinct_conjugateRay (hd a b hab)
    | inr k => exact hd a b hab
  have hWn (i j : Fin n) (p : OtherMixedPorts i j) : ¬ ProjectivelyHarmonic (W i j p) := by
    rcases p with ⟨p,hp⟩
    cases p with
    | inl k => exact nonharmonic_conjugateRay _ hd hn
    | inr k => exact hn
  have hdet (p : Fin n ⊕ Fin n) : (framePortMatrix V p).conjTranspose.det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det (framePortMatrix_unitary V hVl hVr p)
    rw [det_mul,det_one,hz,zero_mul] at he
    exact zero_ne_one he
  let E (i j : Fin n) (p : OtherMixedPorts i j) (k : Fin 4) :=
    transformWeight (framePortMatrix V p.val).conjTranspose (W i j p k)
  apply native_product_permutation_of_common_frame_grid T.matrix V hl hr hVl hVr E
  · intro i j p a b hab
    exact transformWeight_distinct _ (hdet p.val) (hWd i j p a b hab)
  · intro i j p
    exact transformWeight_nonharmonic _ (hdet p.val) _ (hWd i j p) (hWn i j p)
  · intro i j f
    rw [mixedContract_inFrame]
    have hw : (fun p => transformWeight (framePortMatrix V p.val) (E i j p (f p))) =
        actualMixedWeight (fun p => R (f p)) := by
      funext p
      exact transformWeight_cancel _ (framePortMatrix_unitary V hVl hVr p.val) _
    rw [hw]
    obtain ⟨S,hS⟩ := exists_actual_mixedContract T i j (fun p => R (f p))
    rw [← hS]
    by_cases hs : S.matrix.det = 0
    · left
      simp only [det_mul]
      have hf : (finUnary S.matrix).det = 0 := by
        simpa only [finUnary,det_submatrix_equiv_self] using hs
      rw [hf,mul_zero,zero_mul]
    · exact Or.inr (hframe S hs)

end AmplitudeNorm.CompactRecovery
