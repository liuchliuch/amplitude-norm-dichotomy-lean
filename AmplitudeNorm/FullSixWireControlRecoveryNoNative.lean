import AmplitudeNorm.FullSixWireControlRecoverySourceCap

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

theorem exists_real_resource_of_cap (D : DiagonalUnaryFrame)
    (hD : ∀ b, IsAlgebraic ℚ (D.entry b)) {G : Library}
    (s : Shape) (M : Operator s)
    (hM : M ≠ 0) (hMa : ∀ y x, IsAlgebraic ℚ (M y x))
    (hMr : ∀ y x, (M y x).im = 0)
    (β : Gadget G 2 0) (hβ : (capMatrix β).det ≠ 0)
    (hcap : ∃ ν : ℂ, ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧ ∀ a b,
      (ν * (D.entry a * D.entry b * capCoefficient β a b)).im = 0) :
    ∃ ψ : Bits 6 → ℂ, ∃ κ : ℂ, κ ≠ 0 ∧ IsAlgebraic ℚ κ ∧
      (∀ w, IsAlgebraic ℚ (ψ w)) ∧ (∀ w, (ψ w).im = 0) ∧
      ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Bits 6))‖ = 1 ∧
      gadgetOperator (extractor s β)
        (WithLp.toLp 2 (fun w => frameValue D w * ψ w)) = κ • encodedOperator s M := by
  obtain ⟨ν,hν,hνa,hr⟩ := hcap
  let η := (ν * (D.entry false * D.entry true))⁻¹
  have hη : η ≠ 0 := inv_ne_zero (mul_ne_zero hν (mul_ne_zero (entry_ne_zero D false) (entry_ne_zero D true)))
  have hηa : IsAlgebraic ℚ η := (hνa.mul ((hD false).mul (hD true))).inv
  have hR : ∀ a b, (η * (D.entry a)⁻¹ * capDressing β a b * D.entry b).im = 0 := by
    intro a b
    have he : capDressing β = tensorDressing (capCoefficient β) := by
      funext a b
      simp only [capDressing, tensorDressing, cap_det]
    dsimp only [η]
    rw [he, ← tensorDressing_transport D ν hν (capCoefficient β) a b]
    exact tensorDressing_real _ hr a b
  let r := realDressedRaw D s M β η
  have hra : ∀ w, IsAlgebraic ℚ (r w) := realDressedRaw_algebraic D hD s M hMa β η hηa
  have hrr : ∀ w, (r w).im = 0 := realDressedRaw_real D s M hMr β η hR
  have hr0 : r ≠ 0 := realDressedRaw_ne_zero D s M hM β hβ η hη
  let q : ℂ := (‖(WithLp.toLp 2 r : EuclideanSpace ℂ (Bits 6))‖ : ℂ)⁻¹
  have hq : q ≠ 0 := by
    apply inv_ne_zero
    apply Complex.ofReal_ne_zero.mpr
    apply norm_ne_zero_iff.mpr
    intro hz
    exact hr0 (congrArg WithLp.ofLp hz)
  have hqa : IsAlgebraic ℚ q := (AlgebraicVectorNorm.euclidean_norm_algebraic r hra).inv
  have hka : IsAlgebraic ℚ (dressingScalar s η) :=
    CliffordAlgebraic.algebraic_prod _ _ (by intro i hi; split_ifs <;> first | exact hηa | exact isAlgebraic_one)
  refine ⟨AlgebraicVectorNorm.normalized r, q * dressingScalar s η,
    mul_ne_zero hq (dressingScalar_ne_zero s hη), hqa.mul hka,
    AlgebraicVectorNorm.normalized_algebraic r hra, ?_,
    AlgebraicVectorNorm.normalized_norm r hr0, ?_⟩
  · intro w
    simp [AlgebraicVectorNorm.normalized, Complex.div_im, hrr]
  · have he : (WithLp.toLp 2 (fun w => frameValue D w * AlgebraicVectorNorm.normalized r w) :
        EuclideanSpace ℂ (Bits 6)) = (q * dressingScalar s η) • WithLp.toLp 2 (dressedRaw s M β) := by
      ext w
      change frameValue D w * (r w / _) = (q * dressingScalar s η) * dressedRaw s M β w
      have ht := realDressedRaw_transport D s M β η w
      change frameValue D w * r w = _ at ht
      simp only [div_eq_mul_inv]
      change frameValue D w * (r w * q) = _
      rw [← mul_assoc, ht]
      ring
    rw [he, gadgetOperator_smul]
    congr 1
    unfold gadgetOperator encodedOperator
    rw [dressedRaw_extraction s M β hβ]


/-- Complex control accepts the arbitrary cap-dressed resource in the same
physical diagonal frame; no realness property is needed. -/
theorem exists_complex_resource (D : DiagonalUnaryFrame)
    (hD : ∀ b, IsAlgebraic ℚ (D.entry b)) {G : Library}
    (s : Shape) (M : Operator s) (hM : M ≠ 0)
    (hMa : ∀ y x, IsAlgebraic ℚ (M y x))
    (β : Gadget G 2 0) (hβ : (capMatrix β).det ≠ 0) :
    ∃ ψ : Bits 6 → ℂ, ∃ κ : ℂ, κ ≠ 0 ∧ IsAlgebraic ℚ κ ∧
      (∀ w, IsAlgebraic ℚ (ψ w)) ∧
      ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Bits 6))‖ = 1 ∧
      gadgetOperator (extractor s β)
        (WithLp.toLp 2 (fun w => frameValue D w * ψ w)) = κ • encodedOperator s M := by
  let ψ : Bits 6 → ℂ := fun w => (frameValue D w)⁻¹ * dressedTarget s M β w
  have hf : ∀ w, frameValue D w ≠ 0 := by
    intro w
    exact norm_ne_zero_iff.mp (by rw [frameValue_norm]; norm_num)
  refine ⟨ψ,dressedKappa s M β,dressedKappa_ne_zero s M hM β hβ,
    dressedKappa_algebraic s M hMa β,?_,?_,?_⟩
  · intro w
    exact (frameValue_algebraic D hD w).inv.mul (dressedTarget_algebraic s M hMa β w)
  · have hn : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Bits 6))‖ ^ 2 =
        ‖(WithLp.toLp 2 (dressedTarget s M β) : EuclideanSpace ℂ (Bits 6))‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2,ψ,norm_mul,norm_inv,frameValue_norm,inv_one,one_mul]
    rw [dressedTarget_normalized s M hM β hβ] at hn
    nlinarith [norm_nonneg (WithLp.toLp 2 ψ : EuclideanSpace ℂ (Bits 6))]
  · have he : (fun w => frameValue D w * ψ w) = dressedTarget s M β := by
      funext w
      simp [ψ,← mul_assoc,hf]
    rw [he]
    exact dressedTarget_extraction s M β hβ

/-- Genuine real three-wire control constructs the finite primitive family.
The native gates are not assumed projectively real: only the classified real
reversible-core branch supplies a real actual source and cap. -/
theorem compilers_of_real_control {G : Library}
    (D : DiagonalUnaryFrame) (hD : ∀ b, IsAlgebraic ℚ (D.entry b))
    (h3 : RealControl (framedLie D G 3)) :
    Nonempty (ResourceSimulationGlobal.Compilers G) := by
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
  · obtain ⟨β,hβ⟩ := exists_full_rank_cap D h3
    have hdense := coordinate_complex_density s (sectorFrameUnit D s) fullCoordinates hcomplex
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
    obtain ⟨ψ,κ,hκ,hκa,hψa,hu,hc⟩ := exists_complex_resource D hD
      (ResourcePrimitives.shape P) (ResourcePrimitives.matrix P)
      (ResourcePrimitives.matrix_ne_zero P) (ResourcePrimitives.matrix_algebraic P) β hβ
    exact ResourcePrimitiveCompiler.exists_dyadic
      (complex_local_from_certificate D hD _ _ β (unitsSource A)
        (fun B hB => hA B.val hB) hdense hp ψ κ hκ hκa hψa hu hc)
  · have hdense := FramedRealSectorDensity.real_density D hD s
      (by change 3 ≤ Fintype.card (FullVertex 6); rw [card_full_six]; omega) hSL hreal
    have hbits := coordinate_real_density (fullBitsEquiv 6).symm
      (framedSectorMatrices G s (sectorFrameUnit D s)) hdense
    obtain ⟨β,hβ,hcap⟩ := exists_real_cap_from_source D hD hbits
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
    obtain ⟨ψ,κ,hκ,hκa,hψa,hψr,hu,hc⟩ := exists_real_resource_of_cap D hD
      (ResourcePrimitives.shape P) (ResourcePrimitives.matrix P)
      (ResourcePrimitives.matrix_ne_zero P) (ResourcePrimitives.matrix_algebraic P)
      (ResourcePrimitives.matrix_real P) β hβ hcap
    exact ResourcePrimitiveCompiler.exists_dyadic
      (real_local_from_certificate D hD _ _ β (RealProjectiveSource.realUnits A)
        (fun B hB => RealProjectiveSource.realSource_algebraic A hA hB)
        hcoord hp ψ κ hκ hκa hψa hψr hu hc)

/-- Hardness from actual real three-wire control, without any common native
real-frame, actual cap, projective density, or compiler hypothesis. -/
theorem sharpP_hard_of_real_control {G : Library}
    (D : DiagonalUnaryFrame) (hD : ∀ b, IsAlgebraic ℚ (D.entry b))
    (h3 : RealControl (framedLie D G 3)) (K : ℝ) (hK : 1 < K) :
    TargetStatement.NormRelationSharpPHard G K := by
  obtain ⟨C⟩ := compilers_of_real_control D hD h3
  exact ResourceCountingTransfer.sharpP_hard C K hK

end AmplitudeNorm.FullSixWireControlRecovery
