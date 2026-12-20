import AmplitudeNorm.CoherentUnaryLieRecoveryPencil

/-! The disconnected normalizer of the full compact Pauli algebra is still
projectively unitary, in the scalar-Gram sense needed for pencil exclusion. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Hermitian similarity images force the Gram matrix to commute. -/
theorem gram_commutes_of_hermitian_conjugate (U : UnaryMatrixˣ) {A : UnaryMatrix}
    (hA : A.conjTranspose = A) (himage : (unaryConj U A).conjTranspose = unaryConj U A) :
    A * ((U : UnaryMatrix).conjTranspose * (U : UnaryMatrix)) =
      ((U : UnaryMatrix).conjTranspose * (U : UnaryMatrix)) * A := by
  have h := congrArg (fun M : UnaryMatrix => (U : UnaryMatrix).conjTranspose * M * (U : UnaryMatrix)) himage
  have hleft : (U : UnaryMatrix).conjTranspose * (↑(U⁻¹) : UnaryMatrix).conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul]; simp
  simpa only [unaryConj, Matrix.conjTranspose_mul, hA, mul_assoc, ← mul_assoc
      (U : UnaryMatrix).conjTranspose (↑(U⁻¹) : UnaryMatrix).conjTranspose,
    hleft, one_mul, ← mul_assoc (↑(U⁻¹) : UnaryMatrix) (U : UnaryMatrix),
    Units.inv_mul, mul_one] using h

/-- The common centralizer of the X and Z Pauli axes consists of scalars. -/
theorem scalar_of_commutes_XZ (H : UnaryMatrix)
    (hX : pauli ![1,0,0] * H = H * pauli ![1,0,0])
    (hZ : pauli ![0,0,1] * H = H * pauli ![0,0,1]) :
    H = H 0 0 • (1 : UnaryMatrix) := by
  have h01 := congrArg (fun M : UnaryMatrix => M 0 1) hZ
  have h10 := congrArg (fun M : UnaryMatrix => M 1 0) hZ
  have hd := congrArg (fun M : UnaryMatrix => M 0 1) hX
  simp [pauli, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 hd
  have hz01 : H 0 1 = 0 := by linear_combination (1/2 : ℂ) * h01
  have hz10 : H 1 0 = 0 := by linear_combination (-1/2 : ℂ) * h10
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hz01, hz10, hd]

/-- Every invertible normalizer of all skew Pauli directions has scalar Gram.
This includes disconnected elements, not just the identity component. -/
theorem scalarGram_of_compact_normalizer (U : UnaryMatrixˣ)
    (hcompact : ∀ a : Vector, (unaryConj U (skewPauli a)).conjTranspose =
      -unaryConj U (skewPauli a)) : ScalarGram (U : UnaryMatrix) := by
  have hh : ∀ a : Vector, (unaryConj U (pauli a)).conjTranspose = unaryConj U (pauli a) := by
    intro a
    have he := congrArg (fun M : UnaryMatrix => Complex.I • M) (hcompact a)
    simpa [skewPauli, Matrix.conjTranspose_smul, smul_smul] using he
  refine ⟨((U : UnaryMatrix).conjTranspose * (U : UnaryMatrix)) 0 0, ?_⟩
  exact scalar_of_commutes_XZ _
    (gram_commutes_of_hermitian_conjugate U (pauli_adjoint _) (hh _))
    (gram_commutes_of_hermitian_conjugate U (pauli_adjoint _) (hh _))

/-- A normalizer of an actual full compact tracefree Lie algebra has scalar Gram. -/
theorem scalarGram_of_compact_lie_normalizer (L : LieSubalgebra ℝ UnaryMatrix)
    (hstar : AdjointStable L) (htr : ∀ M ∈ L, M.trace = 0)
    (hK : skewDirections L = ⊤) (hP : hermitianDirections L = ⊥)
    (U : UnaryMatrixˣ) (hnorm : ∀ M ∈ L, unaryConj U M ∈ L) :
    ScalarGram (U : UnaryMatrix) := by
  apply scalarGram_of_compact_normalizer U
  intro a
  apply skewHermitian_of_hermitianDirections_bot L hstar htr hP
  apply hnorm
  change a ∈ skewDirections L
  rw [hK]
  trivial

/-- A nonconstant reversible pencil normalizing an actual Lie algebra rules out
the full compact branch, including its disconnected normalizer. -/
theorem compact_lie_excluded_by_pencil (L : LieSubalgebra ℝ UnaryMatrix)
    (hstar : AdjointStable L) (htr : ∀ M ∈ L, M.trace = 0)
    (hK : skewDirections L = ⊤) (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hnonconstant : ¬ ∃ z : ℂ, B = z • (A : UnaryMatrix))
    (hnorm : ∀ z : ℂ, ∀ U : UnaryMatrixˣ,
      (U : UnaryMatrix) = (A : UnaryMatrix) + z • B →
      ∀ M ∈ L, unaryConj U M ∈ L) : hermitianDirections L ≠ ⊥ := by
  intro hP
  obtain ⟨z,hz,hbad⟩ := exists_invertible_noncompact_pencil A B hnonconstant
  obtain ⟨U,hU⟩ := hz
  apply hbad
  rw [← hU]
  exact scalarGram_of_compact_lie_normalizer L hstar htr hK hP U (hnorm z U hU)

/-- The full-skew branch plus a nonconstant normalizing pencil contains every
complex traceless matrix. This is a derived Lie-algebra conclusion, not an
assumption of the desired real/complex SL group alternative. -/
theorem all_tracefree_of_skew_top_normalizing_pencil (L : LieSubalgebra ℝ UnaryMatrix)
    (hstar : AdjointStable L) (htr : ∀ M ∈ L, M.trace = 0)
    (hK : skewDirections L = ⊤) (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hnonconstant : ¬ ∃ z : ℂ, B = z • (A : UnaryMatrix))
    (hnorm : ∀ z : ℂ, ∀ U : UnaryMatrixˣ,
      (U : UnaryMatrix) = (A : UnaryMatrix) + z • B →
      ∀ M ∈ L, unaryConj U M ∈ L) :
    ∀ M : UnaryMatrix, M.trace = 0 → M ∈ L := by
  have hnot := compact_lie_excluded_by_pencil L hstar htr hK A B hnonconstant hnorm
  rcases hermitianDirections_bot_or_top_of_skew_top L hK with hp | hp
  · exact (hnot hp).elim
  · intro M hm
    obtain ⟨a,b,rfl⟩ := tracefree_pauli_decomposition M hm
    exact L.add_mem (show a ∈ skewDirections L by rw [hK]; trivial)
      (show b ∈ hermitianDirections L by rw [hp]; trivial)

end AmplitudeNorm.CoherentUnaryLieRecovery
