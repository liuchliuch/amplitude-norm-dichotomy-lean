import AmplitudeNorm.CoherentUnaryLieRecoveryPhysical
import AmplitudeNorm.ThreeWireControlExtension

/-! Exact index transport from the classified Fin 2 physical Lie algebra to
Bits 1 control, in the type consumed by native promotion and hardness. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume PhysicalFlowClosure

@[simp] theorem unaryToPhysical_trace (M : UnaryMatrix) :
    (unaryToPhysical M).trace = M.trace := by
  change (∑ i : Bits 1, M (unaryIndex.symm i) (unaryIndex.symm i)) = ∑ i : Fin 2, M i i
  exact unaryIndex.symm.sum_comp (fun i => M i i)

/-- The full complex branch is literally the native downstream ComplexControl
predicate, not merely an isomorphic special-linear group inclusion. -/
theorem physicalUnary_full_iff_complexControl (G : Library) :
    (∀ M : UnaryMatrix, M.trace = 0 → M ∈ physicalUnaryLie G) ↔
      ThreeWireControlExtension.ComplexControl (physicalLie G 1) := by
  constructor
  · intro h M hM
    let N := unaryToPhysical.symm M
    have ht : N.trace = 0 := by
      rw [← unaryToPhysical_trace N]
      simpa [N] using hM
    have hh := (mem_physicalUnaryLie G N).mp (h N ht)
    simpa [N] using hh.1
  · intro h M hM
    exact (mem_physicalUnaryLie G M).mpr ⟨h _ (by simpa using hM),hM⟩

/-- The four-way classification with its complex branch already in the exact
Bits 1 physical control type required by native control promotion. -/
theorem physical_classification_control (G : Library) :
    MatrixToral (physicalUnaryLie G) ∨
    (∀ M : UnaryMatrix, M ∈ physicalUnaryLie G ↔ M.trace = 0 ∧ M.conjTranspose = -M) ∨
    UnitaryRealForm (physicalUnaryLie G) ∨
    ThreeWireControlExtension.ComplexControl (physicalLie G 1) := by
  rcases physicalUnaryLie_classification G with ht | hc | hr | hf
  · exact Or.inl ht
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl hr))
  · exact Or.inr (Or.inr (Or.inr ((physicalUnary_full_iff_complexControl G).mp
      (fun M hM => (hf M).mpr hM))))

end AmplitudeNorm.CoherentUnaryLieRecovery
