import AmplitudeNorm.MonomialEvaluation
import AmplitudeNorm.BoundaryContraction
import AmplitudeNorm.CircuitUnitarity

/-! # Monomial libraries cannot produce an invertible unary filter
Computational boundary restriction can erase entire columns. Nonzero determinant
is used explicitly to ensure that every input column has a surviving endpoint.
-/
namespace AmplitudeNorm

/-- An invertible square computational submatrix of a monomial unitary is unitary.
Neither the submatrix nor a general postselected map is assumed monomial. -/
theorem boundaryMatrix_unitary_of_monomial
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ei eo : α ↪ β) (U : Matrix β β ℂ)
    (hcol : ∀ x, ∃! y, U y x ≠ 0)
    (hrow : ∀ y, ∃! x, U y x ≠ 0)
    (hU : U.conjTranspose * U = 1)
    (hdet : (boundaryMatrix ei eo U).det ≠ 0) :
    (boundaryMatrix ei eo U).conjTranspose * boundaryMatrix ei eo U = 1 := by
  classical
  have survives : ∀ x : α, ∃ y : α, U (eo y) (ei x) ≠ 0 := by
    intro x
    by_contra h
    push Not at h
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero x h)
  ext i j
  obtain ⟨y, hy⟩ := survives i
  have unique : ∀ z, U z (ei i) ≠ 0 → z = eo y :=
    fun z hz => (hcol (ei i)).unique hz hy
  have off : ∀ z, z ≠ eo y → U z (ei i) = 0 := by
    intro z hz
    by_contra hn
    exact hz (unique z hn)
  have weight : star (U (eo y) (ei i)) * U (eo y) (ei i) = 1 := by
    have hu := congrFun (congrFun hU (ei i)) (ei i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hu
    rw [Finset.sum_eq_single (eo y)] at hu
    · exact hu
    · intro z hz hzy
      simp [off z hzy]
    · simp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, boundaryMatrix]
  rw [Finset.sum_eq_single y]
  · by_cases hij : i = j
    · subst j
      simpa using weight
    · have hz : U (eo y) (ei j) = 0 := by
        by_contra hn
        exact hij (ei.injective ((hrow (eo y)).unique hy hn))
      simp [hz, hij]
  · intro z hz hzy
    have hne : eo z ≠ eo y := fun h => hzy (eo.injective h)
    simp [off (eo z) hne]
  · simp

/-- Every invertible square physical gadget over a monomial library is unitary,
even when it uses arbitrary private width and computational postselection. -/
theorem Gadget.unitary_of_monomial_library {G : Library} {n : ℕ}
    (hG : ∀ g, IsMonomial (G.matrix g)) (T : Gadget G n n)
    (hdet : T.matrix.det ≠ 0) : T.matrix.conjTranspose * T.matrix = 1 := by
  have hm := MonomialEvaluation.circuit_isMonomial hG T.circuit
  exact boundaryMatrix_unitary_of_monomial
    (boundaryEncoding T.inputPorts T.initialBits)
    (boundaryEncoding T.outputPorts T.finalBits) T.circuit.eval hm.1 hm.2
    (CircuitUnitarity.circuit_left_unitary T.circuit) hdet

/-- Monomiality is a genuine obstruction to the physical unary-filter criterion. -/
theorem Library.not_hasUnaryFilter_of_monomial {G : Library}
    (hG : ∀ g, IsMonomial (G.matrix g)) : ¬ G.HasUnaryFilter := by
  rintro ⟨T, hdet, hnot⟩
  apply hnot
  refine ⟨1, zero_lt_one, ?_⟩
  simpa using T.unitary_of_monomial_library hG hdet

end AmplitudeNorm
