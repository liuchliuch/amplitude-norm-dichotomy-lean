import AmplitudeNorm.NoFilterProductPaths
import AmplitudeNorm.CompactUnaryTwoByTwo

namespace AmplitudeNorm.NoFilter

open CompactUnary

/-- In a product-preserving circuit, a unary gadget either follows a single
unitary path up to a scalar, or separates into input and output factors. -/
theorem product {G : Library} (h : ∀ g, IsProductPreserving (G.matrix g)) :
    ¬ G.HasUnaryFilter := by
  classical
  rintro ⟨T, hdet, hfilter⟩
  obtain ⟨p, c, A, _, hA, he⟩ := circuit_paths h T.circuit
  let a := T.inputPorts 0
  have fixed (q : Fin 1 ↪ Fin T.width) (v : Bits T.width) (x : Bits 1)
      (i : Fin T.width) (hi : i ≠ q 0) : fillPorts q v x i = v i := by
    apply fillPorts_off_port
    rintro ⟨j, rfl⟩
    exact hi (congrArg q (Subsingleton.elim j 0))
  let rest (y : Bits 1) := c * ∏ i ∈ Finset.univ.erase a,
    A i (fillPorts T.outputPorts T.finalBits y (p i)) (T.initialBits i)
  have entry (y x : Bits 1) : T.matrix y x =
      rest y * A a (fillPorts T.outputPorts T.finalBits y (p a)) (x 0) := by
    rw [Gadget.matrix, Circuit.amplitude, he,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
    rw [show fillPorts T.inputPorts T.initialBits x a = x 0 from
      fillPorts_on_port _ _ _ _, ← mul_assoc]
    unfold rest
    congr 2
    apply Finset.prod_congr rfl
    intro i hi
    rw [fixed _ _ _ _ (Finset.mem_erase.mp hi).1]
  by_cases hp : p a = T.outputPorts 0
  · -- Every other path is pinned at both ends.
    let s := c * ∏ i ∈ Finset.univ.erase a, A i (T.finalBits (p i)) (T.initialBits i)
    have hrest (y : Bits 1) : rest y = s := by
      unfold rest s
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      have hi' : p i ≠ T.outputPorts 0 := fun e =>
        (Finset.mem_erase.mp hi).1 (p.injective (e.trans hp.symm))
      rw [fixed _ _ _ _ hi']
    let U : QMatrix 1 := (A a).submatrix unaryBits.symm unaryBits.symm
    have hU : U.conjTranspose * U = 1 := by
      unfold U
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, (hA a).1]
      ext y x
      simp [Matrix.one_apply, unaryBits.symm.injective.eq_iff]
    have hM : T.matrix = s • U := by
      ext y x
      rw [entry, hrest, hp, fillPorts_on_port]
      rfl
    have hs : s ≠ 0 := by
      intro hs
      apply hdet
      rw [hM, hs, zero_smul, Matrix.det_zero]
    apply hfilter
    refine ⟨Complex.normSq s, Complex.normSq_pos.mpr hs, ?_⟩
    rw [hM, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU]
    rw [show star s * s = (Complex.normSq s : ℂ) from Complex.normSq_eq_conj_mul_self.symm]
  · -- The path from the input ends at a fixed bit, giving rank at most one.
    apply hdet
    rw [unary_det]
    simp only [entry, fixed _ _ _ _ hp]
    ring

end AmplitudeNorm.NoFilter
