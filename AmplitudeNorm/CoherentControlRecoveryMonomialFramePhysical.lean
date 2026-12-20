import AmplitudeNorm.CoherentControlRecoveryMonomialFrameContractions
import AmplitudeNorm.CoherentControlRecoveryMonomialFrameTransport

/-! The generic inverse output gives membership in the actual reversible
unary group, with exactly the same matrix coordinates as mixed contractions. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CompactUnary CoherentUnaryLieRecovery CoherentUnaryLieResume

theorem unaryToPhysical_finUnary (T : QMatrix 1) : unaryToPhysical (finUnary T) = T := by
  have he : unaryIndex = unaryFin := by ext i j; rfl
  change T.submatrix (fun x => unaryFin (unaryIndex.symm x))
    (fun x => unaryFin (unaryIndex.symm x)) = T
  rw [he]
  simp
  rfl

/-- Both directions of the physical generic inverse are retained. -/
theorem physical_group_of_unary_inverse {G : Library} (T : QMatrix 1)
    (hd : T.det ≠ 0)
    (hT : T ∈ PhysicalFlowClosure.physicalClosure G 1)
    (hi : T⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1) :
    ∃ u : UnaryMatrixˣ, u ∈ physicalUnaryGroup G ∧ (u : UnaryMatrix) = finUnary T := by
  let u : UnaryMatrixˣ :=
    { val := finUnary T
      inv := finUnary T⁻¹
      val_inv := by rw [← finUnary_mul, Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hd), finUnary_one]
      inv_val := by rw [← finUnary_mul, Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hd), finUnary_one] }
  refine ⟨u, ⟨?_, ?_⟩, rfl⟩
  · change unaryToPhysical (finUnary T) ∈ PhysicalFlowClosure.physicalClosure G 1
    rwa [unaryToPhysical_finUnary]
  · change unaryToPhysical (finUnary T⁻¹) ∈ PhysicalFlowClosure.physicalClosure G 1
    rwa [unaryToPhysical_finUnary]

end AmplitudeNorm.CoherentControlRecovery
