import AmplitudeNorm.CliffordAnchorFold
import AmplitudeNorm.CliffordAnchorField

/-!
# Exact polynomial-time simulation in a common diagonal Clifford frame

The literal complex frame is first algebraicized without assuming an algebraic
frame as extra input. The machine evolves a signed Pauli tableau and a nonzero
basis anchor, retains exact global phase as a word over a fixed finite alphabet,
and extracts amplitudes by genuine phase-aware elimination. Every variable list
operation and exact number-field operation is backed by the actual bit-costed
TM2 machines. A fixed rational-linear retraction returns the answer in the
original library field and original target encoding.
-/
noncomputable section
namespace AmplitudeNorm.CliffordMachine
open CliffordTableau CliffordAnchorSemantics CliffordAnchorTransition StabilizerRatioMachine
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives RelationalOracle

variable (G : Library) (D : DiagonalUnaryFrame) (hDa : ∀ b, IsAlgebraic ℚ (D.entry b))
variable (hD : ∀ g, IsClifford (D.conjugate (G.matrix g)))

def outputData (r : RawInstance) : CliffordAnchorField.OutputData G :=
  let s := CliffordAnchorFold.evaluateRaw G D hD r
  (rawRatio (s.1,(r.2.2.2,s.2.1)),s.2.2,r.2.2.2,r.2.2.1)

theorem fp_outputData : FP rawInstanceCodec (CliffordAnchorField.outputEncoding G)
    (outputData G D hD) := by
  have hs := CliffordAnchorFold.fp_evaluateRaw G D hD
  have hrows := hs.comp (fp_fst rawLabelEncoding.list
    (BitEncoding.bool.list.prod (patternEncoding G).list))
  have ht := hs.comp (fp_snd rawLabelEncoding.list
    (BitEncoding.bool.list.prod (patternEncoding G).list))
  have hz := ht.comp (fp_fst BitEncoding.bool.list (patternEncoding G).list)
  have hw := ht.comp (fp_snd BitEncoding.bool.list (patternEncoding G).list)
  have hr := fp_snd BitEncoding.nat (rawGateCodec.list.prod (BitEncoding.bool.list.prod BitEncoding.bool.list))
  have he := hr.comp (fp_snd rawGateCodec.list (BitEncoding.bool.list.prod BitEncoding.bool.list))
  have hx := he.comp (fp_fst BitEncoding.bool.list BitEncoding.bool.list)
  have hy := he.comp (fp_snd BitEncoding.bool.list BitEncoding.bool.list)
  have hk := (hrows.pair (hy.pair hz)).comp fp_rawRatio
  exact hk.pair (hw.pair (hy.pair hx))

def evaluateRaw (r : RawInstance) : (CliffordAnchorField.field G D hDa hD).fixedField :=
  CliffordAnchorField.output G D hDa hD (outputData G D hD r)

theorem fp_evaluateRaw : FP rawInstanceCodec (CliffordAnchorField.field G D hDa hD).fieldEncoding
    (evaluateRaw G D hDa hD) :=
  (fp_outputData G D hD).comp (CliffordAnchorField.fp_output G D hDa hD)

theorem evaluateRaw_instance (i : Instance G) :
    (evaluateRaw G D hDa hD (instanceRaw i) : ℂ) = i.amplitude := by
  let s := CliffordAnchorSemantics.run G D hD i.circuit (CliffordAnchorSemantics.initial G i.input)
  have hr := final_represents G D hD i.circuit i.input
  have hv := relative_of_represents G D s (i.circuit.frameEval D) i.input hr i.output
  unfold evaluateRaw outputData
  rw [CliffordAnchorFold.evaluateRaw_physical]
  change (CliffordAnchorField.output G D hDa hD
    (rawRatio (s.1.map encodeLabel,(List.ofFn i.output,List.ofFn s.2.1)),s.2.2,
      List.ofFn i.output,List.ofFn i.input) : ℂ) = _
  have hk : rawRatio (s.1.map encodeLabel,(List.ofFn i.output,List.ofFn s.2.1)) ≤ 4 :=
    rawRelative_le_four (StabilizerBasisMachine.rawBuild (s.1.map encodeLabel),
      (List.ofFn i.output,List.ofFn s.2.1))
  rw [CliffordAnchorField.coe_output G D hDa hD
    (rawRatio (s.1.map encodeLabel,(List.ofFn i.output,List.ofFn s.2.1))) hk s.2.2 i.output i.input]
  rw [rawRatio_physical]
  change _ * anchorAmplitude G D s * (D.tensorEntry i.output / D.tensorEntry i.input) = _
  rw [← hv,Instance.amplitude,Circuit.amplitude_from_frame]
  have hi : (D.tensorEntry i.input)⁻¹ = star (D.tensorEntry i.input) :=
    inv_eq_of_mul_eq_one_left (D.star_mul_tensorEntry i.input)
  rw [div_eq_mul_inv,hi]
  ring

/-- The original third easy branch, including exact phase and the original
number-field encoding. No simulator or elimination hypothesis remains. -/
theorem exactAmplitudeFP (hG : G.HasCommonDiagonalCliffordFrame) : TargetStatement.ExactAmplitudeFP G := by
  obtain ⟨D,hDa,hD⟩ := CliffordFrameAlgebraic.exists_algebraic_frame G hG
  have hview : FP (circuitCodec G) rawInstanceCodec (instanceRaw (G := G)) :=
    fp_code_view _ _ _ (fun _ => rfl)
  exact LibraryFieldRetraction.exactAmplitudeFP_of_extension G
    (CliffordAnchorField.field G D hDa hD) (CliffordAnchorField.library_le G D hDa hD)
    (fun i => evaluateRaw G D hDa hD (instanceRaw i))
    (hview.comp (fp_evaluateRaw G D hDa hD)) (evaluateRaw_instance G D hDa hD)

end AmplitudeNorm.CliffordMachine
