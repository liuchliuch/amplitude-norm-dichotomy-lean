import AmplitudeNorm.CoherentUnaryLieRecoveryRealFrame

/-! Complete actual-matrix classification of adjoint-stable traceless real unary
Lie algebras. No physical coherence, nondiscreteness, or group integration is
silently assumed by this purely mathematical theorem. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A toral algebra is contained in one complex Hermitian Pauli line. -/
def MatrixToral (L : LieSubalgebra ℝ UnaryMatrix) : Prop :=
  ∃ n : Vector, n ≠ 0 ∧ ∀ M ∈ L, ∃ z : ℂ, M = z • pauli n

/-- The exact real traceless matrices after a unitary mathematical coordinate change. -/
def UnitaryRealForm (L : LieSubalgebra ℝ UnaryMatrix) : Prop :=
  ∃ U : UnaryMatrix, U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 ∧
    ∀ M : UnaryMatrix, M ∈ L ↔ M.trace = 0 ∧
      ∀ i j, ((U * M * U.conjTranspose) i j).im = 0

/-- The full compact branch is exactly su(2), not just contained in it. -/
theorem compact_exact_of_directions (L : LieSubalgebra ℝ UnaryMatrix)
    (hstar : AdjointStable L) (htr : ∀ M ∈ L, M.trace = 0)
    (hK : skewDirections L = ⊤) (hP : hermitianDirections L = ⊥) :
    ∀ M : UnaryMatrix, M ∈ L ↔ M.trace = 0 ∧ M.conjTranspose = -M := by
  intro M
  constructor
  · intro hm
    exact ⟨htr M hm, skewHermitian_of_hermitianDirections_bot L hstar htr hP hm⟩
  · rintro ⟨ht,hs⟩
    obtain ⟨a,b,rfl⟩ := tracefree_pauli_decomposition M ht
    simp only [Matrix.conjTranspose_add, skewPauli_adjoint, pauli_adjoint] at hs
    have hb : pauli b = 0 := by
      linear_combination (norm := module) (1/2 : ℝ) • hs
    have hb0 : b = 0 := pauli_injective (hb.trans pauli_zero.symm)
    simp only [hb0, pauli_zero, add_zero]
    change a ∈ skewDirections L
    rw [hK]
    trivial

/-- Classification into toral, exact compact, unitarily real sl₂, or full complex
sl₂. Every alternative is a statement about the actual matrix members of L. -/
theorem adjoint_stable_tracefree_classification (L : LieSubalgebra ℝ UnaryMatrix)
    (hstar : AdjointStable L) (htr : ∀ M ∈ L, M.trace = 0) :
    MatrixToral L ∨
    (∀ M : UnaryMatrix, M ∈ L ↔ M.trace = 0 ∧ M.conjTranspose = -M) ∨
    UnitaryRealForm L ∨
    (∀ M : UnaryMatrix, M ∈ L ↔ M.trace = 0) := by
  rcases skewDirections_classification L with hK | ⟨n,hn,hK⟩ | hK
  · left
    rcases hermitianDirections_bot_or_line_of_skew_bot L hK with hP | ⟨n,hn,hP⟩
    · refine ⟨![0,0,1], ?_, ?_⟩
      · intro h; have he := congrArg (fun v : Vector => v 2) h; norm_num at he
      · intro M hm
        exact toral_matrix_scalar L hstar htr (by rw [hK]; exact bot_le)
          (by rw [hP]; exact bot_le) hm
    · exact ⟨n,hn,fun M hm => toral_matrix_scalar L hstar htr
        (by rw [hK]; exact bot_le) (le_of_eq hP) hm⟩
  · rcases hermitianDirections_toral_or_plane L hn hK with hP | hP
    · exact Or.inl ⟨n,hn,fun M hm => toral_matrix_scalar L hstar htr (le_of_eq hK) hP hm⟩
    · exact Or.inr (Or.inr (Or.inl (plane_unitarily_real_of_nonzero_axis L hstar htr hn hK hP)))
  · rcases hermitianDirections_bot_or_top_of_skew_top L hK with hP | hP
    · exact Or.inr (Or.inl (compact_exact_of_directions L hstar htr hK hP))
    · right; right; right
      intro M
      refine ⟨htr M, ?_⟩
      intro ht
      obtain ⟨a,b,rfl⟩ := tracefree_pauli_decomposition M ht
      exact L.add_mem (show a ∈ skewDirections L by rw [hK]; trivial)
        (show b ∈ hermitianDirections L by rw [hP]; trivial)

end AmplitudeNorm.CoherentUnaryLieRecovery
