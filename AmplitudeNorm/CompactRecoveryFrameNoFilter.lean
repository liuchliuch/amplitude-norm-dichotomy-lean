import AmplitudeNorm.CompactRecoveryFrameLibrary

/-! No-filter is invariant under the semantic diagonal-coordinate library.
The proof descends any alleged filter to an actual original gadget. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CliffordFrameAlgebraic
variable {n : ℕ}

theorem conjugate_scalar (D : DiagonalUnaryFrame) (A : QMatrix n) (c : ℂ) :
    D.conjugate (c • A) = c • D.conjugate A := by
  ext y x
  simp only [DiagonalUnaryFrame.conjugate, Matrix.smul_apply, smul_eq_mul]
  ring

theorem scalarUnitary_conjugate (D : DiagonalUnaryFrame) (A : QMatrix n)
    (hA : IsScalarUnitary A) : IsScalarUnitary (D.conjugate A) := by
  obtain ⟨q,hq,he⟩ := hA
  refine ⟨q,hq,?_⟩
  rw [← conjugate_star, ← D.conjugate_mul, he, conjugate_scalar, D.conjugate_one]

theorem scalarUnitary_smul (A : QMatrix n) (hA : IsScalarUnitary A)
    (c : ℂ) (hc : c ≠ 0) : IsScalarUnitary (c • A) := by
  obtain ⟨q,hq,he⟩ := hA
  refine ⟨Complex.normSq c * q, mul_pos (Complex.normSq_pos.mpr hc) hq, ?_⟩
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, he, smul_smul]
  have hs : star c * c = (Complex.normSq c : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  rw [hs, Complex.ofReal_mul]

theorem unframeGadget_square_matrix {G : Library} {D : AlgebraicDiagonalFrame}
    (S : Gadget (frameLibrary G D) n n) :
    S.matrix = privateFramePhase D.frame S • D.frame.conjugate (unframeGadget S).matrix := by
  ext y x
  exact unframeGadget_matrix S y x

/-- An alleged coordinate filter supplies an actual original filter with
exactly the same circuit and boundaries. -/
theorem frameLibrary_no_filter {G : Library} (hG : ¬ G.HasUnaryFilter)
    (D : AlgebraicDiagonalFrame) : ¬ (frameLibrary G D).HasUnaryFilter := by
  rintro ⟨S,hd,hn⟩
  have hs := unframeGadget_square_matrix S
  have hc := privateFramePhase_ne_zero D.frame S
  have hd' : (unframeGadget S).matrix.det ≠ 0 := by
    intro hz
    apply hd
    rw [hs, Matrix.det_smul, conjugate_det, hz, mul_zero]
  have hu : IsScalarUnitary (unframeGadget S).matrix := by
    by_contra h
    exact hG ⟨unframeGadget S,hd',h⟩
  apply hn
  rw [hs]
  exact scalarUnitary_smul _ (scalarUnitary_conjugate D.frame _ hu) _ hc

end AmplitudeNorm.CompactRecovery
