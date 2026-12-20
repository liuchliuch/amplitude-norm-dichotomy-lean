import AmplitudeNorm.CliffordPlacement
import AmplitudeNorm.CompactRecoveryFrameNoFilter
import AmplitudeNorm.NoFilterCliffordSlice

/-! # A common diagonal Clifford frame precludes a unary filter

In the common frame, the full circuit is Clifford. Fixing the private bits
at the input and output contributes a nonzero scalar. The two open ports
retain the diagonal change of basis. Both operations preserve scalar unitarity. -/
namespace AmplitudeNorm.NoFilter
open CircuitUnitarity CliffordFrameAlgebraic CompactRecovery

private theorem unframe_scalar_unitary (D : DiagonalUnaryFrame) (A : QMatrix 1)
    (c : ℂ) (hc : c ≠ 0) (h : IsScalarUnitary (c • D.conjugate A)) :
    IsScalarUnitary A := by
  have hu := scalarUnitary_smul _ h c⁻¹ (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc] at hu
  obtain ⟨q, hq, he⟩ := hu
  refine ⟨q, hq, ?_⟩
  ext y x
  rw [D.entry_of_conjugate (_ * _) y x, D.entry_of_conjugate (_ • _) y x,
    D.conjugate_mul, conjugate_star, he, conjugate_scalar, D.conjugate_one]

private theorem framed_slice {G : Library} (D : DiagonalUnaryFrame) (T : Gadget G 1 1)
    (y x : Bits 1) :
    (privateFramePhase D T • D.conjugate T.matrix : QMatrix 1) y x =
      T.circuit.frameEval D (fillPorts T.outputPorts T.finalBits y)
        (fillPorts T.inputPorts T.initialBits x) := by
  rw [Circuit.frameEval_eq]
  simp only [Matrix.smul_apply, smul_eq_mul, DiagonalUnaryFrame.conjugate,
    Gadget.matrix, Circuit.amplitude, frame_tensorEntry_fill, privateFramePhase, star_mul]
  ring

/-- In a common diagonal Clifford frame every invertible unary gadget is scalar-unitary. -/
theorem clifford {G : Library} (h : G.HasCommonDiagonalCliffordFrame) : ¬ G.HasUnaryFilter := by
  obtain ⟨D, hD⟩ := h
  rintro ⟨T, hd, hn⟩
  have hl : (T.circuit.frameEval D).conjTranspose * T.circuit.frameEval D = 1 := by
    rw [Circuit.frameEval_eq]
    exact conjugate_left_unitary D _ (circuit_left_unitary _)
  have hc := privateFramePhase_ne_zero D T
  apply hn
  apply unframe_scalar_unitary D _ _ hc
  apply clifford_submatrix _ hl (mul_eq_one_comm.mp hl)
    (CliffordPlacement.frameEval_isClifford G D hD T.circuit)
    T.inputPorts T.outputPorts T.initialBits T.finalBits _ (framed_slice D T)
  rw [Matrix.det_smul, conjugate_det]
  exact mul_ne_zero (pow_ne_zero _ hc) hd

end AmplitudeNorm.NoFilter
