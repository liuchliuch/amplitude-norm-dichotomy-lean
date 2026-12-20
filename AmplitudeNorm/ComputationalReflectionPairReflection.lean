import AmplitudeNorm.ComputationalReflectionPairPlacements
import AmplitudeNorm.PauliConjugationExtraction

/-! Actual circuit reflection products yield every two-head X image in the
same diagonal frame. Neither reflection subtraction nor frame changes are
introduced as physical gates. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflection
open CircuitTensor CircuitUnitarity CliffordPlacement PauliCentralizer PauliAlgebra
open PauliGeneratorClosure PauliConjugationExtraction CliffordFrameAlgebraic

 theorem product_translation_zero {n : ℕ} (R S : QMatrix n) (v w : Bits n)
    (hR : WeightedTranslation R v) (hS : WeightedTranslation S w)
    (y x : Bits n) (hne : y ≠ xorBits (xorBits v w) x) : (R*S) y x=0 := by
  obtain ⟨f,hfm,hf⟩ := hR
  obtain ⟨g,hgm,hg⟩ := hS
  rw [mul_weighted_translation R S w g hg,hf]
  have he : translate v (translate w x)=xorBits (xorBits v w) x := by
    ext i
    exact (Bool.xor_assoc _ _ _).symm
  rw [he,if_neg hne,zero_mul]

 theorem framed_circuit_Z_image {G : Library} (D : DiagonalUnaryFrame)
    (hD : ∀ n, ∀ U : Circuit G n, ∀ i : Fin n,
      IsPauli (D.conjugate (U.eval*basisZ i*U.eval.conjTranspose)))
    {n : ℕ} (U : Circuit G n) (i : Fin n) :
    IsPauli (D.conjugate U.eval * Z (singleBit i) * (D.conjugate U.eval).conjTranspose) := by
  have h := hD n U i
  simpa only [D.conjugate_mul,conjugate_star,frame_basisZ,basisZ_eq,frame_Z] using h

 theorem framed_circuit_allZ_image {G : Library} (D : DiagonalUnaryFrame)
    (hD : ∀ n, ∀ U : Circuit G n, ∀ i : Fin n,
      IsPauli (D.conjugate (U.eval*basisZ i*U.eval.conjTranspose)))
    {n : ℕ} (U : Circuit G n) (b : Bits n) :
    IsPauli (D.conjugate U.eval * Z b * (D.conjugate U.eval).conjTranspose) := by
  apply conjugate_family_of_single _
    (conjugate_left_unitary D _ (circuit_left_unitary U)) _ Z Z_zero
    (fun a b => (Z_xor a b).symm) (framed_circuit_Z_image D hD U) b
  rw [← conjugate_star,← D.conjugate_mul,circuit_right_unitary,D.conjugate_one]

 theorem framed_reflection_image {G : Library} (D : DiagonalUnaryFrame)
    (hD : ∀ n, ∀ U : Circuit G n, ∀ i : Fin n,
      IsPauli (D.conjugate (U.eval*basisZ i*U.eval.conjTranspose)))
    {n : ℕ} (W U : Circuit G n) (i : Fin n) :
    IsPauli (D.conjugate W.eval * D.conjugate (U.eval*basisZ i*U.eval.conjTranspose) *
      (D.conjugate W.eval).conjTranspose) := by
  rw [← conjugate_star,← D.conjugate_mul,← D.conjugate_mul]
  have he : W.eval*(U.eval*basisZ i*U.eval.conjTranspose)*W.eval.conjTranspose=
      (U++W).eval*basisZ i*(U++W).eval.conjTranspose := by
    rw [Circuit.eval_append,Matrix.conjTranspose_mul]
    noncomm_ring
  rw [he]
  exact hD n (U++W) i

/-- Two placed copies of one actual reflection share all fresh tail wires.
Their product has a two-head translation, so its Pauli Z/phase factor can be
cancelled after conjugating by any actual circuit. -/
theorem framed_pair_X_image {G : Library} (D : DiagonalUnaryFrame)
    (hD : ∀ n, ∀ U : Circuit G n, ∀ i : Fin n,
      IsPauli (D.conjugate (U.eval*basisZ i*U.eval.conjTranspose)))
    {m : ℕ} (V : Circuit G (m+1)) (k : Fin (m+1)) (v : Bits (m+1))
    (hv : WeightedTranslation (V.eval*basisZ k*V.eval.conjTranspose) v) (h0 : v 0=true)
    {d : ℕ} (a b : Fin d) (W : Circuit G (d+m)) :
    IsPauli (D.conjugate W.eval *
      X (xorBits (singleBit (left d m a)) (singleBit (left d m b))) *
      (D.conjugate W.eval).conjTranspose) := by
  let p := headAt d m a
  let q := headAt d m b
  let A := (embed p V).eval*basisZ (p k)*(embed p V).eval.conjTranspose
  let B := (embed q V).eval*basisZ (q k)*(embed q V).eval.conjTranspose
  have hA : WeightedTranslation A (extendBits p v) := by
    dsimp [A]
    rw [embed_reflection]
    exact lift_weighted_translation p _ v hv
  have hB : WeightedTranslation B (extendBits q v) := by
    dsimp [B]
    rw [embed_reflection]
    exact lift_weighted_translation q _ v hv
  have hW := conjugate_left_unitary D W.eval (circuit_left_unitary W)
  apply conjugate_X_of_translation _ hW (D.conjugate A*D.conjugate B)
  · exact mul_isPauli (hD _ (embed p V) (p k)) (hD _ (embed q V) (q k))
  · intro y x hne
    rw [← D.conjugate_mul]
    have hz : (A*B) y x=0 := by
      apply product_translation_zero A B _ _ hA hB
      simpa only [p,q,headAt_pair_translation a b v h0] using hne
    simp [DiagonalUnaryFrame.conjugate,hz]
  · rw [conjugate_mul _ _ _ hW]
    exact mul_isPauli (framed_reflection_image D hD W (embed p V) (p k))
      (framed_reflection_image D hD W (embed q V) (q k))
  · exact framed_circuit_allZ_image D hD W

end AmplitudeNorm.ComputationalReflection
