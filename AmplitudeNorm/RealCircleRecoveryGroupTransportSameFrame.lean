import AmplitudeNorm.RealCircleRecoveryGroupTransport

/-! Real SL integration retaining the exact semantic frame from the Lie
classification, so circle and control are proved in one and the same frame. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume ClosedSubgroupLie
open scoped Matrix.Norms.L2Operator
noncomputable local instance sameFrameNormedAlgebraRat : NormedAlgebra ℚ UnaryMatrix :=
  NormedAlgebra.restrictScalars ℚ ℂ UnaryMatrix

def realFormBackFrame (U : UnaryMatrix) (hUl : U.conjTranspose * U = 1)
    (hUr : U * U.conjTranspose = 1) : UnaryMatrixˣ := ⟨U.conjTranspose,U,hUl,hUr⟩

theorem physicalUnary_real_SL_in_frame (G : Library) (U : UnaryMatrix)
    (hUl : U.conjTranspose * U = 1) (hUr : U * U.conjTranspose = 1)
    (hreal : ∀ M : UnaryMatrix, M ∈ physicalUnaryLie G ↔ M.trace = 0 ∧
      ∀ i j, ((U * M * U.conjTranspose) i j).im = 0) :
    ((MulAut.conj (realFormBackFrame U hUl hUr)).toMonoidHom.comp
      (RealComplexControlIntegration.realSLtoComplexGL (ι := Fin 2))).range ≤
        physicalUnaryGroup G := by
  let u := realFormBackFrame U hUl hUr
  apply SpecialLinearGeneration.range_le_of_transvections
  intro i j hij t
  let E : UnaryMatrix := Matrix.single i j (t : ℂ)
  let X : UnaryMatrix := U.conjTranspose * E * U
  have hE : E.trace = 0 := Matrix.trace_single_eq_of_ne i j (t : ℂ) hij
  have hX : X ∈ physicalUnaryLie G := by
    apply (hreal X).mpr
    constructor
    · dsimp [X]
      rw [Matrix.trace_mul_cycle, hUr, one_mul]
      exact hE
    · have he : U * X * U.conjTranspose = E := by
        dsimp [X]
        have hc (N : UnaryMatrix) : U * (U.conjTranspose * N) = N := by
          rw [← mul_assoc,hUr,one_mul]
        simp [mul_assoc,hc,hUr]
      rw [he]
      intro a b
      simp only [E, Matrix.single_apply]
      split_ifs <;> simp
  obtain ⟨v,hv,he⟩ := (mem_closedMatrixLieSubalgebra_iff _ (isClosed_physicalUnaryGroup G) X).mp
    ((physicalUnaryLie_iff_closedGroup G X).mp hX).1 1
  have hve : v = ((MulAut.conj u).toMonoidHom.comp
      RealComplexControlIntegration.realSLtoComplexGL) (Matrix.SpecialLinearGroup.transvection hij t) := by
    apply Units.ext
    rw [he,one_smul]
    change NormedSpace.exp ((u : UnaryMatrix) * E * (↑(u⁻¹) : UnaryMatrix)) = _
    rw [NormedSpace.exp_units_conj, SpecialLinearGeneration.exp_single hij]
    change (u : UnaryMatrix) * (1 + Matrix.single i j (t : ℂ)) * (↑(u⁻¹) : UnaryMatrix) = _
    congr 2
    ext a b
    simp [RealComplexControlIntegration.realSLtoComplexGL, Matrix.SpecialLinearGroup.toGL,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.map_apply,Matrix.single_apply,Matrix.one_apply]
    split_ifs <;> simp
  simpa [hve] using hv

end AmplitudeNorm.CoherentUnaryLieRecovery
