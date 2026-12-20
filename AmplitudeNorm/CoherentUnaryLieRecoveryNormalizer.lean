import AmplitudeNorm.CoherentUnaryLieRecoveryAxis

/-! Toral normalizers preserve the Pauli eigenpair. All conjugations are actual
matrix conjugations; no special-linear alternative is assumed. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The quadratic Pauli identity, including its scalar normalization. -/
theorem pauli_sq (n : Vector) : pauli n * pauli n = ((n ⬝ᵥ n : ℝ) : ℂ) • (1 : UnaryMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, vec3_dotProduct, vecHead, vecTail] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- Conjugation by an invertible unary matrix. -/
def unaryConj (U : UnaryMatrixˣ) (M : UnaryMatrix) : UnaryMatrix :=
  (U : UnaryMatrix) * M * (↑(U⁻¹) : UnaryMatrix)

@[simp] theorem unaryConj_one (U : UnaryMatrixˣ) : unaryConj U 1 = 1 := by
  simp [unaryConj]
@[simp] theorem unaryConj_add (U : UnaryMatrixˣ) (M N : UnaryMatrix) :
    unaryConj U (M + N) = unaryConj U M + unaryConj U N := by
  simp [unaryConj, mul_add, add_mul]
@[simp] theorem unaryConj_smul (U : UnaryMatrixˣ) (z : ℂ) (M : UnaryMatrix) :
    unaryConj U (z • M) = z • unaryConj U M := by
  simp [unaryConj]
@[simp] theorem unaryConj_neg (U : UnaryMatrixˣ) (M : UnaryMatrix) :
    unaryConj U (-M) = -unaryConj U M := by
  simp [unaryConj]
@[simp] theorem unaryConj_mul (U : UnaryMatrixˣ) (M N : UnaryMatrix) :
    unaryConj U (M * N) = unaryConj U M * unaryConj U N := by
  simp [unaryConj, mul_assoc]

/-- Similarity cannot rescale a nonzero involution except by a sign. -/
theorem conjugate_involution_sign (U : UnaryMatrixˣ) {A : UnaryMatrix}
    (hA : A * A = 1) {z : ℂ} (hz : unaryConj U A = z • A) :
    z = 1 ∨ z = -1 := by
  have hs : (z * z) • (1 : UnaryMatrix) = 1 := by
    calc
      _ = (z • A) * (z • A) := by simp [smul_smul, hA]
      _ = unaryConj U (A * A) := by rw [unaryConj_mul, hz]
      _ = 1 := by simp [hA]
  have hz2 : z * z = 1 := by simpa using congrArg (fun M : UnaryMatrix => M 0 0) hs
  have hf : (z - 1) * (z + 1) = 0 := by linear_combination hz2
  rcases mul_eq_zero.mp hf with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

/-- Normalizing the complex Pauli line forces preservation of its unoriented axis. -/
theorem pauli_line_normalizer_sign (U : UnaryMatrixˣ) {n : Vector}
    (hn : n ⬝ᵥ n = 1) (hline : ∃ z : ℂ, unaryConj U (pauli n) = z • pauli n) :
    unaryConj U (pauli n) = pauli n ∨ unaryConj U (pauli n) = -pauli n := by
  obtain ⟨z,hz⟩ := hline
  have hA : pauli n * pauli n = 1 := by simp [pauli_sq, hn]
  rcases conjugate_involution_sign U hA hz with rfl | rfl
  · exact Or.inl (by simpa using hz)
  · exact Or.inr (by simpa using hz)

/-- The two spectral projections of a unit Bloch axis. -/
def polePlus (n : Vector) : UnaryMatrix := (1/2 : ℂ) • (1 + pauli n)
def poleMinus (n : Vector) : UnaryMatrix := (1/2 : ℂ) • (1 - pauli n)

/-- Normalizers fix both poles or swap them, with one common choice of sign. -/
theorem pauli_normalizer_preserves_pole_pair (U : UnaryMatrixˣ) {n : Vector}
    (hn : n ⬝ᵥ n = 1) (hline : ∃ z : ℂ, unaryConj U (pauli n) = z • pauli n) :
    (unaryConj U (polePlus n) = polePlus n ∧ unaryConj U (poleMinus n) = poleMinus n) ∨
    (unaryConj U (polePlus n) = poleMinus n ∧ unaryConj U (poleMinus n) = polePlus n) := by
  rcases pauli_line_normalizer_sign U hn hline with hp | hm
  · left
    simp [polePlus, poleMinus, sub_eq_add_neg, hp]
  · right
    simp [polePlus, poleMinus, sub_eq_add_neg, hm]

/-- Lie-algebra stability supplies complex-line normalization in the toral case.
Only forward conjugation stability is needed. -/
theorem toral_lie_normalizer_pauli_line (L : LieSubalgebra ℝ UnaryMatrix)
    (hstar : AdjointStable L) (htr : ∀ M ∈ L, M.trace = 0)
    {n : Vector} (hK : skewDirections L = Submodule.span ℝ {n})
    (hP : hermitianDirections L ≤ Submodule.span ℝ {n}) (U : UnaryMatrixˣ)
    (hnorm : ∀ M ∈ L, unaryConj U M ∈ L) :
    ∃ z : ℂ, unaryConj U (pauli n) = z • pauli n := by
  have hnK : skewPauli n ∈ L := by
    change n ∈ skewDirections L
    rw [hK]
    exact Submodule.subset_span (by simp)
  obtain ⟨z,hz⟩ := toral_matrix_scalar L hstar htr (le_of_eq hK) hP (hnorm _ hnK)
  refine ⟨-Complex.I * z, ?_⟩
  have he := congrArg (fun M : UnaryMatrix => (-Complex.I) • M) hz
  simpa [skewPauli, smul_smul] using he

/-- Actual toral Lie normalizers preserve the common pair of spectral poles. -/
theorem toral_lie_normalizer_preserves_poles (L : LieSubalgebra ℝ UnaryMatrix)
    (hstar : AdjointStable L) (htr : ∀ M ∈ L, M.trace = 0)
    {n : Vector} (hn : n ⬝ᵥ n = 1)
    (hK : skewDirections L = Submodule.span ℝ {n})
    (hP : hermitianDirections L ≤ Submodule.span ℝ {n}) (U : UnaryMatrixˣ)
    (hnorm : ∀ M ∈ L, unaryConj U M ∈ L) :
    (unaryConj U (polePlus n) = polePlus n ∧ unaryConj U (poleMinus n) = poleMinus n) ∨
    (unaryConj U (polePlus n) = poleMinus n ∧ unaryConj U (poleMinus n) = polePlus n) :=
  pauli_normalizer_preserves_pole_pair U hn
    (toral_lie_normalizer_pauli_line L hstar htr hK hP U hnorm)

/-- Conjugation intertwines the actual vector action. -/
theorem unaryConj_mulVec (U : UnaryMatrixˣ) (A : UnaryMatrix) (v : Fin 2 → ℂ) :
    unaryConj U A *ᵥ ((U : UnaryMatrix) *ᵥ v) = (U : UnaryMatrix) *ᵥ (A *ᵥ v) := by
  simp [unaryConj, Matrix.mulVec_mulVec, mul_assoc]

/-- Invertible matrices do not kill an eigenvector. -/
theorem unit_mulVec_ne_zero (U : UnaryMatrixˣ) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    (U : UnaryMatrix) *ᵥ v ≠ 0 := by
  intro hz
  have he := congrArg (fun w => (↑(U⁻¹) : UnaryMatrix) *ᵥ w) hz
  simp [Matrix.mulVec_mulVec] at he
  exact hv he

/-- The spectral poles have the expected nonzero-eigenvector interpretation. -/
theorem polePlus_fixed_iff (n : Vector) (v : Fin 2 → ℂ) :
    polePlus n *ᵥ v = v ↔ pauli n *ᵥ v = v := by
  simp only [polePlus, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  constructor
  · intro h; linear_combination (norm := module) (2 : ℂ) • h
  · intro h; rw [h]; module

theorem poleMinus_fixed_iff (n : Vector) (v : Fin 2 → ℂ) :
    poleMinus n *ᵥ v = v ↔ pauli n *ᵥ v = -v := by
  simp only [poleMinus, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  constructor
  · intro h; linear_combination (norm := module) (-2 : ℂ) • h
  · intro h; rw [h]; module

/-- A normalizer transports the two eigenspaces with the same sign choice.
Nonzero vectors remain nonzero by `unit_mulVec_ne_zero`, so this is an actual
preservation or interchange of the projective eigenpoles. -/
theorem pauli_normalizer_eigenpair (U : UnaryMatrixˣ) {n : Vector}
    (hn : n ⬝ᵥ n = 1) (hline : ∃ z : ℂ, unaryConj U (pauli n) = z • pauli n) :
    (∀ v : Fin 2 → ℂ, ∀ s : ℂ, pauli n *ᵥ v = s • v →
      pauli n *ᵥ ((U : UnaryMatrix) *ᵥ v) = s • ((U : UnaryMatrix) *ᵥ v)) ∨
    (∀ v : Fin 2 → ℂ, ∀ s : ℂ, pauli n *ᵥ v = s • v →
      pauli n *ᵥ ((U : UnaryMatrix) *ᵥ v) = -s • ((U : UnaryMatrix) *ᵥ v)) := by
  rcases pauli_line_normalizer_sign U hn hline with hp | hm
  · left
    intro v s hv
    have he := unaryConj_mulVec U (pauli n) v
    simpa only [hp, hv, Matrix.mulVec_smul] using he
  · right
    intro v s hv
    have he := unaryConj_mulVec U (pauli n) v
    have he' := congrArg Neg.neg he
    simpa only [hm, hv, Matrix.mulVec_smul, Matrix.neg_mulVec, neg_neg, neg_smul] using he'

/-- The poles really are complementary spectral projections. -/
theorem pole_projection_identities {n : Vector} (hn : n ⬝ᵥ n = 1) :
    polePlus n * polePlus n = polePlus n ∧
    poleMinus n * poleMinus n = poleMinus n ∧
    polePlus n * poleMinus n = 0 ∧ polePlus n + poleMinus n = 1 := by
  have hA : pauli n * pauli n = 1 := by simp [pauli_sq, hn]
  unfold polePlus poleMinus
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_add,
    add_mul, mul_sub, sub_mul, mul_one, one_mul, hA]
  constructor
  · module
  constructor
  · module
  constructor
  · module
  · module

/-- Each pole has trace one, excluding zero and full-space projections. -/
theorem pole_trace (n : Vector) : (polePlus n).trace = 1 ∧ (poleMinus n).trace = 1 := by
  simp [polePlus, poleMinus, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub]

end AmplitudeNorm.CoherentUnaryLieRecovery
