import AmplitudeNorm.ComputationalReflectionParity

/-! The complete actual reflection-structure package used by the remaining
one-site-overlap common-Pauli-frame argument. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflection
open CircuitUnitarity FilteredCircuitProbabilities OddProjectionSeed

/-- Every actual unitary conjugate of a computational reflection is an
even-weight XOR translation with unit-modulus coefficients. -/
theorem unitary_reflection_structure {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (U : Gadget (DaggerLibrary.library G) (1+n) (1+n))
    (hUl : U.matrix.conjTranspose*U.matrix=1) (hUr : U.matrix*U.matrix.conjTranspose=1)
    (i : Fin (1+n)) :
    ∃ v : Bits (1+n), parity v=false ∧
      WeightedTranslation (U.matrix*basisZ i*U.matrix.conjTranspose) v := by
  obtain ⟨v,hv⟩ := unitary_reflection_translation hcoh hf hn U hUl hUr i
  refine ⟨v,?_,hv⟩
  apply physical_translation_even hcoh hf hn (unitaryProjector U i false) v
  rwa [unitaryProjector_reflection U hUr i]

/-- Two genuine reflections with distinct translations commute or anticommute.
Diagonal reflections are included with translation zero. -/
theorem unitary_distinct_reflection_dichotomy {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (U V : Gadget (DaggerLibrary.library G) (1+n) (1+n))
    (hUl : U.matrix.conjTranspose*U.matrix=1) (hUr : U.matrix*U.matrix.conjTranspose=1)
    (hVl : V.matrix.conjTranspose*V.matrix=1) (hVr : V.matrix*V.matrix.conjTranspose=1)
    (i j : Fin (1+n)) {v w : Bits (1+n)}
    (hv : WeightedTranslation (U.matrix*basisZ i*U.matrix.conjTranspose) v)
    (hw : WeightedTranslation (V.matrix*basisZ j*V.matrix.conjTranspose) w) (hne : v ≠ w) :
    let R := U.matrix*basisZ i*U.matrix.conjTranspose
    let S := V.matrix*basisZ j*V.matrix.conjTranspose
    R*S=S*R ∨ R*S=-(S*R) := by
  dsimp only
  have h := physical_distinct_translation_dichotomy hcoh hf hn
    (unitaryProjector U i false) (unitaryProjector V j false) (unitaryProjector V j true)
    (unitaryProjector_complement V hVr j)
    (unitaryProjector_hermitian U i false) (unitaryProjector_hermitian V j false)
    (unitaryProjector_idempotent U hUl i false) (unitaryProjector_idempotent V hVl j false)
    (unitaryProjector_half_trace U hUl i false) (unitaryProjector_half_trace V hVl j false)
    (by rwa [unitaryProjector_reflection U hUr i])
    (by rwa [unitaryProjector_reflection V hVr j]) hne
  simpa only [unitaryProjector_reflection U hUr i,unitaryProjector_reflection V hVr j] using h

 theorem circuit_reflection_structure {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (U : Circuit (DaggerLibrary.library G) (1+n)) (i : Fin (1+n)) :
    ∃ v : Bits (1+n), parity v=false ∧ WeightedTranslation (U.eval*basisZ i*U.eval.conjTranspose) v := by
  simpa only [circuitGadget_matrix] using unitary_reflection_structure hcoh hf hn
    (circuitGadget U) (by simpa using circuit_left_unitary U)
    (by simpa using circuit_right_unitary U) i

 theorem circuit_distinct_reflection_dichotomy {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (U V : Circuit (DaggerLibrary.library G) (1+n)) (i j : Fin (1+n)) {v w : Bits (1+n)}
    (hv : WeightedTranslation (U.eval*basisZ i*U.eval.conjTranspose) v)
    (hw : WeightedTranslation (V.eval*basisZ j*V.eval.conjTranspose) w) (hne : v ≠ w) :
    let R := U.eval*basisZ i*U.eval.conjTranspose
    let S := V.eval*basisZ j*V.eval.conjTranspose
    R*S=S*R ∨ R*S=-(S*R) := by
  simpa only [circuitGadget_matrix] using unitary_distinct_reflection_dichotomy hcoh hf hn
    (circuitGadget U) (circuitGadget V) (by simpa using circuit_left_unitary U)
    (by simpa using circuit_right_unitary U) (by simpa using circuit_left_unitary V)
    (by simpa using circuit_right_unitary V) i j
    (by simpa only [circuitGadget_matrix] using hv)
    (by simpa only [circuitGadget_matrix] using hw) hne

end AmplitudeNorm.ComputationalReflection
