import AmplitudeNorm.ThreeWireControlExtensionComplex

/-! Integrating the actual three-to-six-wire generator extension. Full-sector
approximants are literal original-library gadgets, and one fixed frame is retained. -/
namespace AmplitudeNorm.FullSixWireControl
open ThreeWireControlExtension PhysicalFlowClosure PhysicalRestrictionClosure
open FramedSectorControl FramedPhysicalPairing ClosedSubgroupLie
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable local instance {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    NormedAlgebra ℝ (Matrix ι ι ℂ) where
  norm_smul_le := by
    intro r M
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simpa using norm_smul_le (r : ℂ) M
noncomputable local instance {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _

noncomputable def fullSector (n : ℕ) : Finset (Bits n) := Finset.univ
abbrev FullVertex (n : ℕ) := {x : Bits n // x ∈ fullSector n}
instance (n : ℕ) : Nonempty (FullVertex n) := ⟨⟨fun _ => false,Finset.mem_univ _⟩⟩
instance : Nontrivial (FullVertex 6) := ⟨by
  refine ⟨⟨fun _ => false,Finset.mem_univ _⟩,⟨fun _ => true,Finset.mem_univ _⟩,?_⟩
  intro h
  have he := congrArg (fun x : FullVertex 6 => x.val 0) h
  exact Bool.false_ne_true he⟩

noncomputable def fullRestrictionHom (n : ℕ) : QMatrix n →+* Matrix (FullVertex n) (FullVertex n) ℂ where
  toFun := restrict (fullSector n)
  map_one' := restrict_one _
  map_mul' := fun A B => restrict_mul _ A B (by intro i j hi hj; exact (hi (Finset.mem_univ i)).elim)
  map_zero' := rfl
  map_add' := fun _ _ => rfl

theorem full_restriction_closure {G : Library} {n : ℕ} {M : QMatrix n}
    (hM : M ∈ physicalClosure G n) : restrict (fullSector n) M ∈ restrictionClosure G (fullSector n) := by
  have h := image_closure_subset_closure_image (PhysicalSectorHopping.continuous_restrict (fullSector n))
    (Set.mem_image_of_mem (restrict (fullSector n)) hM)
  apply (closure_mono ?_) h
  rintro N ⟨A,⟨T,z,hz,rfl⟩,rfl⟩
  exact ⟨T,(by intro i j hi hj; exact (hi (Finset.mem_univ i)).elim),z,hz,rfl⟩

theorem full_restriction_generator {G : Library} {n : ℕ} {X : QMatrix n}
    (hX : X ∈ physicalLie G n) : restrict (fullSector n) X ∈
      closedMatrixLieSubalgebra (sectorGroup G (fullSector n)) (isClosed_sectorGroup G (fullSector n)) := by
  rw [mem_closedMatrixLieSubalgebra_iff]
  intro t
  apply exponential_in_reversibleCore
  intro s
  have he := NormedSpace.map_exp (fullRestrictionHom n)
    (PhysicalSectorHopping.continuous_restrict (fullSector n)) (s • X)
  change restrict (fullSector n) (NormedSpace.exp (s • X)) =
    NormedSpace.exp (s • restrict (fullSector n) X) at he
  rw [← he]
  exact full_restriction_closure (hX s)

theorem framed_full_restriction_generator (D : DiagonalUnaryFrame) {G : Library} {n : ℕ}
    {X : QMatrix n} (hX : X ∈ framedLie D G n) : restrict (fullSector n) X ∈
      closedMatrixLieSubalgebra (framedSectorGroup D G (fullSector n))
        (framedSectorGroup_closed D G (fullSector n)) := by
  obtain ⟨Y,hY,rfl⟩ := hX
  have h := conjugate_group_generator _ (isClosed_sectorGroup G (fullSector n))
    (sectorFrameUnit D (fullSector n)) (full_restriction_generator hY)
  rwa [restrict_frame] at h

theorem restrict_single_full {n : ℕ} (y x : FullVertex n) (c : ℂ) :
    restrict (fullSector n) (Matrix.single y.val x.val c) = Matrix.single y x c := by
  ext u v
  simp only [restrict_apply,Matrix.single_apply,Subtype.ext_iff]

/-- SL(64,R) in the original full-six-wire reversible physical closure, in one
common unary diagonal frame. Realness of individual approximants is not inferred. -/
theorem real_SL (D : DiagonalUnaryFrame) {G : Library}
    (h3 : RealControl (framedLie D G 3)) :
    (RealComplexControlIntegration.realSLtoComplexGL (ι := FullVertex 6)).range ≤
      framedSectorGroup D G (fullSector 6) := by
  apply RealComplexControlIntegration.real_sl_le_of_units _ (framedSectorGroup_closed D G (fullSector 6))
  intro y x hyx
  rw [← restrict_single_full]
  exact framed_full_restriction_generator D
    (framed_real_units D h3 y.val x.val (fun h => hyx (Subtype.ext h)))

/-- SL(64,C) in actual six-wire full-sector closure. -/
theorem complex_SL {G : Library} (h3 : ComplexControl (physicalLie G 3)) :
    (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (FullVertex 6) ℂ →*
      (Matrix (FullVertex 6) (FullVertex 6) ℂ)ˣ).range ≤ sectorGroup G (fullSector 6) := by
  obtain ⟨hE,hI⟩ := physical_complex_units h3
  apply PhysicalControlIntegration.complex_sl_le_of_units _ (isClosed_sectorGroup G (fullSector 6))
  · intro y x hyx
    rw [← restrict_single_full]
    exact full_restriction_generator (hE y.val x.val (fun h => hyx (Subtype.ext h)))
  · intro y x hyx
    rw [← restrict_single_full]
    exact full_restriction_generator (hI y.val x.val (fun h => hyx (Subtype.ext h)))

/-- The complex extension also commutes with a fixed common frame. -/
theorem framed_complex_SL (D : DiagonalUnaryFrame) {G : Library}
    (h3 : ComplexControl (framedLie D G 3)) :
    (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (FullVertex 6) ℂ →*
      (Matrix (FullVertex 6) (FullVertex 6) ℂ)ˣ).range ≤ framedSectorGroup D G (fullSector 6) := by
  obtain ⟨hE,hI⟩ := framed_complex_units D h3
  apply PhysicalControlIntegration.complex_sl_le_of_units _ (framedSectorGroup_closed D G (fullSector 6))
  · intro y x hyx
    rw [← restrict_single_full]
    exact framed_full_restriction_generator D (hE y.val x.val (fun h => hyx (Subtype.ext h)))
  · intro y x hyx
    rw [← restrict_single_full]
    exact framed_full_restriction_generator D (hI y.val x.val (fun h => hyx (Subtype.ext h)))

end AmplitudeNorm.FullSixWireControl
