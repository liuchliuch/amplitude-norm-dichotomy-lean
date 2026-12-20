import AmplitudeNorm.ComputationalReflectionPhysical

/-! The reflection family is produced by actual unitary gadgets. Both spectral
projectors are literal directed gadgets, while the reflection is only algebra. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflection
open CircuitUnitarity FilteredCircuitProbabilities

def unitaryProjector {G : Library} {n : ℕ}
    (U : Gadget (DaggerLibrary.library G) (1+n) (1+n)) (i : Fin (1+n)) (b : Bool) :
    Gadget (DaggerLibrary.library G) (1+n) (1+n) :=
  GadgetComposition.compose
    (GadgetComposition.compose (DaggerLibrary.daggerGadget U) (basisProjector _ i b)) U

 theorem unitaryProjector_matrix {G : Library} {n : ℕ}
    (U : Gadget (DaggerLibrary.library G) (1+n) (1+n)) (i : Fin (1+n)) (b : Bool) :
    (unitaryProjector U i b).matrix=U.matrix*basisProjection i b*U.matrix.conjTranspose := by
  simp only [unitaryProjector,GadgetComposition.compose_matrix,DaggerLibrary.daggerGadget_matrix,
    basisProjector_matrix,Matrix.mul_assoc]

 theorem unitaryProjector_hermitian {G : Library} {n : ℕ}
    (U : Gadget (DaggerLibrary.library G) (1+n) (1+n)) (i : Fin (1+n)) (b : Bool) :
    (unitaryProjector U i b).matrix.IsHermitian := by
  rw [unitaryProjector_matrix]
  change (U.matrix*basisProjection i b*U.matrix.conjTranspose).conjTranspose = _
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    (basisProjection_hermitian i b).eq,Matrix.mul_assoc]

 theorem unitaryProjector_idempotent {G : Library} {n : ℕ}
    (U : Gadget (DaggerLibrary.library G) (1+n) (1+n))
    (hU : U.matrix.conjTranspose*U.matrix=1) (i : Fin (1+n)) (b : Bool) :
    (unitaryProjector U i b).matrix*(unitaryProjector U i b).matrix=(unitaryProjector U i b).matrix := by
  rw [unitaryProjector_matrix]
  calc
    _ = U.matrix*(basisProjection i b*(U.matrix.conjTranspose*U.matrix)*basisProjection i b)*
        U.matrix.conjTranspose := by noncomm_ring
    _ = _ := by rw [hU,Matrix.mul_one,basisProjection_idempotent]

 theorem unitaryProjector_complement {G : Library} {n : ℕ}
    (U : Gadget (DaggerLibrary.library G) (1+n) (1+n))
    (hU : U.matrix*U.matrix.conjTranspose=1) (i : Fin (1+n)) :
    (unitaryProjector U i true).matrix=1-(unitaryProjector U i false).matrix := by
  simp only [unitaryProjector_matrix,basisProjection_complement,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_one,hU]

 theorem unitaryProjector_half_trace {G : Library} {n : ℕ}
    (U : Gadget (DaggerLibrary.library G) (1+n) (1+n))
    (hU : U.matrix.conjTranspose*U.matrix=1) (i : Fin (1+n)) (b : Bool) :
    (unitaryProjector U i b).matrix.trace=(1 : QMatrix (1+n)).trace/2 := by
  rw [unitaryProjector_matrix,Matrix.trace_mul_cycle,hU,Matrix.one_mul,basisProjection_half_trace]

 theorem unitaryProjector_reflection {G : Library} {n : ℕ}
    (U : Gadget (DaggerLibrary.library G) (1+n) (1+n))
    (hU : U.matrix*U.matrix.conjTranspose=1) (i : Fin (1+n)) :
    reflection (unitaryProjector U i false).matrix=U.matrix*basisZ i*U.matrix.conjTranspose := by
  rw [unitaryProjector_matrix,← basisProjection_reflection]
  simp only [reflection,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hU]

/-- Every genuine conjugated computational reflection is a weighted XOR
translation, with translation zero covering the diagonal alternative. -/
theorem unitary_reflection_translation {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (U : Gadget (DaggerLibrary.library G) (1+n) (1+n))
    (hUl : U.matrix.conjTranspose*U.matrix=1) (hUr : U.matrix*U.matrix.conjTranspose=1)
    (i : Fin (1+n)) :
    ∃ v : Bits (1+n), WeightedTranslation (U.matrix*basisZ i*U.matrix.conjTranspose) v := by
  let P := unitaryProjector U i false
  let C := unitaryProjector U i true
  have hh := unitaryProjector_hermitian U i false
  have hi := unitaryProjector_idempotent U hUl i false
  rw [← unitaryProjector_reflection U hUr i]
  by_cases hd : Diagonal P.matrix
  · refine ⟨fun _ => false,weighted_translation_of_diagonal (reflection P.matrix) ?_ ?_⟩
    · intro x y hxy
      simp [reflection,Matrix.add_apply,Matrix.sub_apply,hxy,hd x y hxy]
    · rw [(reflection_hermitian P.matrix hh).eq,reflection_square P.matrix hi]
  · obtain ⟨v,hv,he⟩ := physical_reflection_translation hcoh hf hn P C
      (unitaryProjector_complement U hUr i) hh hi hd
    exact ⟨v,he⟩

/-- In particular native circuits satisfy the reflection translation theorem;
unitarity is derived, not an added compact-rigidity hypothesis. -/
theorem circuit_reflection_translation {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (U : Circuit (DaggerLibrary.library G) (1+n)) (i : Fin (1+n)) :
    ∃ v : Bits (1+n), WeightedTranslation (U.eval*basisZ i*U.eval.conjTranspose) v := by
  simpa only [circuitGadget_matrix] using unitary_reflection_translation hcoh hf hn
    (circuitGadget U) (by simpa using circuit_left_unitary U)
    (by simpa using circuit_right_unitary U) i

end AmplitudeNorm.ComputationalReflection
