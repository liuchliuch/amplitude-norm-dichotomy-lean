import AmplitudeNorm.SixWeightMatrixUnits

/-! Integration of real matrix units inside a complex closed group. This does
not assert that the physical approximants have real entries. -/
namespace AmplitudeNorm.RealComplexControlIntegration
open Matrix Matrix.SpecialLinearGroup ClosedSubgroupLie
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

noncomputable def realSLtoComplexGL : SpecialLinearGroup ι ℝ →* (Matrix ι ι ℂ)ˣ :=
  toGL.comp (SpecialLinearGroup.map Complex.ofRealHom)

@[simp] theorem realSLtoComplexGL_coe (M : SpecialLinearGroup ι ℝ) :
    (realSLtoComplexGL M : Matrix ι ι ℂ) = (M : Matrix ι ι ℝ).map Complex.ofReal := rfl

theorem transvection_mem (H : Subgroup (Matrix ι ι ℂ)ˣ)
    (hH : IsClosed (H : Set (Matrix ι ι ℂ)ˣ)) {i j : ι} (hij : i ≠ j)
    (hE : Matrix.single i j (1 : ℂ) ∈ closedMatrixLieSubalgebra H hH) (t : ℝ) :
    realSLtoComplexGL (SpecialLinearGroup.transvection hij t) ∈ H := by
  have hT := PhysicalControlIntegration.complex_transvection_mem H hH hij (t : ℂ)
    (by simpa [Matrix.smul_single,Complex.real_smul] using
      (closedMatrixLieSubalgebra H hH).smul_mem t hE)
  have he : realSLtoComplexGL (SpecialLinearGroup.transvection hij t) =
      toGL (SpecialLinearGroup.transvection hij (t : ℂ)) := by
    apply Units.ext
    change (1 + Matrix.single i j t).map Complex.ofReal = 1 + Matrix.single i j (t : ℂ)
    ext a b
    simp only [Matrix.map_apply,Matrix.add_apply,Matrix.single_apply,Matrix.one_apply]
    split_ifs <;> simp
  exact he ▸ hT

theorem real_sl_le_of_units (H : Subgroup (Matrix ι ι ℂ)ˣ)
    (hH : IsClosed (H : Set (Matrix ι ι ℂ)ˣ))
    (hE : ∀ i j, i ≠ j → Matrix.single i j (1 : ℂ) ∈ closedMatrixLieSubalgebra H hH) :
    (realSLtoComplexGL (ι := ι)).range ≤ H := by
  apply SpecialLinearGeneration.range_le_of_transvections realSLtoComplexGL H
  intro i j hij t
  exact transvection_mem H hH hij (hE i j hij) t

open SelectedSectorWords PhysicalRestrictionClosure

instance sixWeightNontrivial : Nontrivial SixWeightConnectivity.Vertex := by
  exact ⟨by decide⟩

/-- From the original no-coherence/filter hypotheses, the exact weight-three
reversible physical closure contains an embedded copy of SL(20,R). -/
theorem sixWeight_real_SL {G : Library} (hG : ¬ G.HasForwardCoherence) (hf : G.HasUnaryFilter)
    (hW : AllSelectedWeight G) :
    (realSLtoComplexGL (ι := SixWeightConnectivity.Vertex)).range ≤ sectorGroup G sixWeight :=
  real_sl_le_of_units _ (isClosed_sectorGroup G sixWeight)
    (SixWeightMatrixUnits.physical_units hG hf hW)

end AmplitudeNorm.RealComplexControlIntegration
