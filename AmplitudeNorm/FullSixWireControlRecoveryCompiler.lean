import AmplitudeNorm.FullSixWireControlRecoveryResource

/-! The real-frame resource certificate feeds the existing executable scalar
compiler. No cap is a premise of the final three-wire-control endpoint. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.FullSixWireControlRecovery
open FullSixWireControlResume FullSixWireControl DualRailResource
open ActualSectorCompilerSource PhysicalRestrictionClosure FramedSectorControl
open ThreeWireControlExtension FramedPhysicalPairing
open PhysicalExtraction CompilerResourceExtraction
open scoped MatrixGroups

private theorem indexed_norm (ψ : Bits 6 → ℂ) :
    ‖(WithLp.toLp 2 (ψ ∘ bitCoordinates) : EuclideanSpace ℂ (Option (Fin 63)))‖ =
      ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Bits 6))‖ := by
  have h : ‖(WithLp.toLp 2 (ψ ∘ bitCoordinates) : EuclideanSpace ℂ (Option (Fin 63)))‖ ^ 2 =
      ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Bits 6))‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, WithLp.ofLp_toLp, Function.comp_def]
    exact Equiv.sum_comp bitCoordinates (fun w => ‖ψ w‖ ^ 2)
  nlinarith [norm_nonneg (WithLp.toLp 2 (ψ ∘ bitCoordinates) : EuclideanSpace ℂ (Option (Fin 63))),
    norm_nonneg (WithLp.toLp 2 ψ : EuclideanSpace ℂ (Bits 6))]

private theorem embedding_vector (D : DiagonalUnaryFrame) (ψ : Bits 6 → ℂ) :
    (framedEmbedding bitCoordinates (fun j => frameValue D (bitCoordinates j))).mulVec
      (ψ ∘ bitCoordinates) = fun w => frameValue D w * ψ w := by
  rw [framedEmbedding_mulVec]
  funext w
  obtain ⟨j,rfl⟩ := bitCoordinates.surjective w
  exact basisEmbedding_on bitCoordinates bitCoordinates.injective _ j

private theorem initial_columns (D : DiagonalUnaryFrame) (hD : ∀ b, IsAlgebraic ℚ (D.entry b)) :
    ∀ j, ∃ x : Bits 6, ∃ phase : ℂ, phase ≠ 0 ∧ IsAlgebraic ℚ phase ∧
      (framedEmbedding bitCoordinates (fun j => frameValue D (bitCoordinates j))).mulVec
        (Pi.single j 1) = phase • Pi.single x 1 := by
  intro j
  refine ⟨bitCoordinates j,frameValue D (bitCoordinates j),?_,frameValue_algebraic D hD _,
    framedEmbedding_column bitCoordinates _ j⟩
  exact norm_ne_zero_iff.mp (by rw [frameValue_norm]; norm_num)

private theorem complex_local_from_certificate {G : Library}
    (D : DiagonalUnaryFrame) (hD : ∀ b, IsAlgebraic ℚ (D.entry b))
    (s : Shape) (M : Operator s) (β : Gadget G 2 0)
    (S : Set (GL (Option (Fin 63)) ℂ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin 63)) ℂ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (hphysical : ∀ B ∈ S, ∃ T : Gadget G 6 6, ∃ ν : ℂ,
      ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧
      T.matrix * framedEmbedding bitCoordinates (fun j => frameValue D (bitCoordinates j)) =
        ν • (framedEmbedding bitCoordinates (fun j => frameValue D (bitCoordinates j)) * B.val))
    (ψ : Bits 6 → ℂ) (κ : ℂ) (hκ : κ ≠ 0) (hκa : IsAlgebraic ℚ κ)
    (hψa : ∀ w, IsAlgebraic ℚ (ψ w))
    (hu : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Bits 6))‖ = 1)
    (hc : gadgetOperator (extractor s β) (WithLp.toLp 2 (fun w => frameValue D w * ψ w)) =
      κ • encodedOperator s M) : LocalCompiler G s M β κ := by
  apply ComplexScalarResource.local_resource
    (framedEmbedding bitCoordinates (fun j => frameValue D (bitCoordinates j)))
    (framedEmbedding_norm bitCoordinates bitCoordinates.injective _ (fun j => frameValue_norm D _))
    (initial_columns D hD) S halg hdense hphysical
    (ψ ∘ bitCoordinates) (fun j => hψa (bitCoordinates j)) ((indexed_norm ψ).trans hu)
    (extractor s β) κ hκ hκa (encodedOperator s M) ?_
  rw [embedding_vector]
  exact hc

private theorem real_local_from_certificate {G : Library}
    (D : DiagonalUnaryFrame) (hD : ∀ b, IsAlgebraic ℚ (D.entry b))
    (s : Shape) (M : Operator s) (β : Gadget G 2 0)
    (S : Set (GL (Option (Fin 63)) ℝ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin 63)) ℝ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (hphysical : ∀ B ∈ S, ∃ T : Gadget G 6 6, ∃ ν : ℂ,
      ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧
      T.matrix * framedEmbedding bitCoordinates (fun j => frameValue D (bitCoordinates j)) =
        ν • (framedEmbedding bitCoordinates (fun j => frameValue D (bitCoordinates j)) * B.val.map Complex.ofReal))
    (ψ : Bits 6 → ℂ) (κ : ℂ) (hκ : κ ≠ 0) (hκa : IsAlgebraic ℚ κ)
    (hψa : ∀ w, IsAlgebraic ℚ (ψ w))
    (hψr : ∀ w, (ψ w).im = 0)
    (hu : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Bits 6))‖ = 1)
    (hc : gadgetOperator (extractor s β) (WithLp.toLp 2 (fun w => frameValue D w * ψ w)) =
      κ • encodedOperator s M) : LocalCompiler G s M β κ := by
  let r : Option (Fin 63) → ℝ := fun j => (ψ (bitCoordinates j)).re
  have hl : RealProjectiveWords.liftVec r = ψ ∘ bitCoordinates := by
    funext j
    apply Complex.ext
    · rfl
    · exact (hψr _).symm
  have hr : ‖(WithLp.toLp 2 r : EuclideanSpace ℝ (Option (Fin 63)))‖ = 1 := by
    rw [← RealProjectiveWords.lift_norm r, hl, indexed_norm, hu]
  apply RealScalarResource.local_resource
    (framedEmbedding bitCoordinates (fun j => frameValue D (bitCoordinates j)))
    (framedEmbedding_norm bitCoordinates bitCoordinates.injective _ (fun j => frameValue_norm D _))
    (initial_columns D hD) S halg hdense hphysical
    r (fun j => (FixedAlgebraicApproximation.algebraic_re_im _ (hψa (bitCoordinates j))).1) hr
    (extractor s β) κ hκ hκa (encodedOperator s M) ?_
  rw [hl]
  rw [embedding_vector]
  exact hc

/-- Real three-wire control plus the original common-real-frame property
constructs all six local compilers. There is no cap premise. -/
theorem compilers_of_real_three_no_cap {G : Library}
    (D : DiagonalUnaryFrame) (hD : ∀ b, IsAlgebraic ℚ (D.entry b))
    (hG : NativeProjectivelyReal D G) (h3 : RealControl (framedLie D G 3)) :
    Nonempty (ResourceSimulationGlobal.Compilers G) := by
  obtain ⟨β,hβ⟩ := exists_full_rank_cap D h3
  let s := fullSector 6
  let A := coordinateSource fullCoordinates (framedSectorMatrices G s (sectorFrameUnit D s))
  have hA : ∀ B ∈ A, ∀ i j, IsAlgebraic ℚ (B i j) := by
    intro B hB
    obtain ⟨hu,hi⟩ := sectorFrame_algebraic D hD s
    exact coordinateSource_algebraic fullCoordinates _
      (fun M hM => framedSector_algebraic s _ hu hi hM) hB
  have hSL := real_SL D h3
  rcases ClosedGroupComplexAlternative.complex_SL_or_projectively_real
    (framedSectorGroup D G s) (framedSectorGroup_closed D G s) hSL with hcomplex | hreal
  · have hdense := coordinate_complex_density s (sectorFrameUnit D s) fullCoordinates hcomplex
    have hp : ∀ B ∈ unitsSource A, ∃ T : Gadget G 6 6, ∃ ν : ℂ,
        ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧
        T.matrix * framedEmbedding bitCoordinates (fun j => frameValue D (bitCoordinates j)) =
          ν • (framedEmbedding bitCoordinates (fun j => frameValue D (bitCoordinates j)) * B.val) := by
      intro B hB
      obtain ⟨T,he⟩ := normalized_source_physical D s fullCoordinates hB
      refine ⟨T,1,one_ne_zero,isAlgebraic_one,?_⟩
      have hcoord : (bitCoordinates : Option (Fin 63) → Bits 6) = fun j => (fullCoordinates j).val := rfl
      rw [hcoord]
      simpa only [one_smul] using he
    refine ⟨fun P => Classical.choice ?_⟩
    obtain ⟨ψ,κ,hκ,hκa,hψa,hψr,hu,hc⟩ := exists_real_resource D hD hG
      (ResourcePrimitives.shape P) (ResourcePrimitives.matrix P)
      (ResourcePrimitives.matrix_ne_zero P) (ResourcePrimitives.matrix_algebraic P)
      (ResourcePrimitives.matrix_real P) β hβ
    exact ResourcePrimitiveCompiler.exists_dyadic
      (complex_local_from_certificate D hD _ _ β (unitsSource A)
        (fun B hB => hA B.val hB) hdense hp ψ κ hκ hκa hψa hu hc)
  · have hdense := FramedRealSectorDensity.real_density D hD s
      (by change 3 ≤ Fintype.card (FullVertex 6); rw [card_full_six]; omega) hSL hreal
    have hcoord := coordinate_real_density fullCoordinates (framedSectorMatrices G s (sectorFrameUnit D s)) hdense
    have hp : ∀ B ∈ RealProjectiveSource.realUnits A, ∃ T : Gadget G 6 6, ∃ ν : ℂ,
        ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧
        T.matrix * framedEmbedding bitCoordinates (fun j => frameValue D (bitCoordinates j)) =
          ν • (framedEmbedding bitCoordinates (fun j => frameValue D (bitCoordinates j)) * B.val.map Complex.ofReal) := by
      intro B hB
      obtain ⟨M,hM,z,hz,hza,hzM⟩ := hB
      change z • M = (B.val).map Complex.ofReal at hzM
      obtain ⟨T,he⟩ := normalized_source_physical D s fullCoordinates hM
      refine ⟨T,z⁻¹,inv_ne_zero hz,hza.inv,?_⟩
      rw [←hzM,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hz,one_smul]
      exact he
    refine ⟨fun P => Classical.choice ?_⟩
    obtain ⟨ψ,κ,hκ,hκa,hψa,hψr,hu,hc⟩ := exists_real_resource D hD hG
      (ResourcePrimitives.shape P) (ResourcePrimitives.matrix P)
      (ResourcePrimitives.matrix_ne_zero P) (ResourcePrimitives.matrix_algebraic P)
      (ResourcePrimitives.matrix_real P) β hβ
    exact ResourcePrimitiveCompiler.exists_dyadic
      (real_local_from_certificate D hD _ _ β (RealProjectiveSource.realUnits A)
        (fun B hB => RealProjectiveSource.realSource_algebraic A hA hB)
        hcoord hp ψ κ hκ hκa hψa hψr hu hc)

/-- Relation-oracle hardness, still conditional on genuine physical three-wire
control and an algebraic common real frame. No exact odd cap is assumed. -/
theorem sharpP_hard_of_real_three_no_cap {G : Library}
    (D : DiagonalUnaryFrame) (hD : ∀ b, IsAlgebraic ℚ (D.entry b))
    (hG : NativeProjectivelyReal D G) (h3 : RealControl (framedLie D G 3))
    (K : ℝ) (hK : 1 < K) : TargetStatement.NormRelationSharpPHard G K := by
  obtain ⟨C⟩ := compilers_of_real_three_no_cap D hD hG h3
  exact ResourceCountingTransfer.sharpP_hard C K hK

end AmplitudeNorm.FullSixWireControlRecovery
