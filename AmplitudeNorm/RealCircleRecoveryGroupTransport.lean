import AmplitudeNorm.CoherentUnaryLieRecoveryGroupConverse

/-! Closedness and special-linear containment in the exact semantic conjugate
group used by framedPencilMap. C maps framed vectors to physical vectors. -/
noncomputable section
namespace AmplitudeNorm.CoherentRealFrameRecovery
open Matrix CoherentUnaryLieResume CoherentUnaryLieRecovery
open scoped Topology Matrix.Norms.L2Operator

def framedPhysicalGroup (G : Library) (C : UnaryMatrixˣ) : Subgroup UnaryMatrixˣ :=
  (physicalUnaryGroup G).map (MulAut.conj C⁻¹).toMonoidHom

/-- Membership is tested by transporting a framed operation back to physical
coordinates: C u C⁻¹, not the opposite conjugation. -/
theorem mem_framedPhysicalGroup (G : Library) (C u : UnaryMatrixˣ) :
    u ∈ framedPhysicalGroup G C ↔ MulAut.conj C u ∈ physicalUnaryGroup G := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    simpa [MulAut.conj_apply,mul_assoc] using hv
  · intro h
    refine ⟨MulAut.conj C u,h,?_⟩
    simp [MulAut.conj_apply,mul_assoc]

/-- No ambient matrix closedness is asserted. This is closedness inside GL₂. -/
theorem isClosed_framedPhysicalGroup (G : Library) (C : UnaryMatrixˣ) :
    IsClosed (framedPhysicalGroup G C : Set UnaryMatrixˣ) := by
  have he : (framedPhysicalGroup G C : Set UnaryMatrixˣ) =
      (fun u => MulAut.conj C u) ⁻¹' (physicalUnaryGroup G : Set UnaryMatrixˣ) := by
    ext u; exact mem_framedPhysicalGroup G C u
  rw [he]
  apply (isClosed_physicalUnaryGroup G).preimage
  change Continuous (fun u : UnaryMatrixˣ => C*u*C⁻¹)
  fun_prop

/-- Real SL containment transfers into exactly the same framed group as the
physical pencil, with no physical availability assumption on C itself. -/
theorem realSL_le_framedPhysicalGroup (G : Library) (C : UnaryMatrixˣ)
    (hSL : ((MulAut.conj C).toMonoidHom.comp
      (RealComplexControlIntegration.realSLtoComplexGL (ι := Fin 2))).range ≤ physicalUnaryGroup G) :
    (RealComplexControlIntegration.realSLtoComplexGL (ι := Fin 2)).range ≤ framedPhysicalGroup G C := by
  rintro u ⟨g,rfl⟩
  apply (mem_framedPhysicalGroup G C _).mpr
  exact hSL ⟨g,rfl⟩

/-- Conjugating determinant-one matrices by an arbitrary invertible frame stays
in complex SL₂. This proves the normality actually needed by the real branch. -/
theorem conjugate_complexSL_mem_range (C : UnaryMatrixˣ)
    (g : SpecialLinearGroup (Fin 2) ℂ) :
    MulAut.conj C (SpecialLinearGroup.toGL g) ∈
      (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) ℂ →* UnaryMatrixˣ).range := by
  let M : UnaryMatrix := (C : UnaryMatrix)*(g : UnaryMatrix)*(↑C⁻¹ : UnaryMatrix)
  have hd : M.det=1 := by
    have hh := congrArg Matrix.det (Units.mul_inv C)
    simp only [Matrix.det_mul,Matrix.det_one] at hh
    dsimp [M]
    rw [Matrix.det_mul,Matrix.det_mul,g.property,mul_one]
    exact hh
  let g' : SpecialLinearGroup (Fin 2) ℂ := ⟨M,hd⟩
  refine ⟨g',?_⟩
  apply Units.ext
  rfl

/-- Failure of complex SL containment is invariant under semantic conjugation.
The proof uses determinant-one normality, not a new maximality premise. -/
theorem not_complexSL_le_framedPhysicalGroup (G : Library) (C : UnaryMatrixˣ)
    (hnot : ¬ (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) ℂ →* UnaryMatrixˣ).range ≤
      physicalUnaryGroup G) :
    ¬ (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) ℂ →* UnaryMatrixˣ).range ≤
      framedPhysicalGroup G C := by
  intro hSL
  apply hnot
  rintro u ⟨g,rfl⟩
  have hh := (mem_framedPhysicalGroup G C _).mp
    (hSL (conjugate_complexSL_mem_range C⁻¹ g))
  simpa [MulAut.conj_apply,mul_assoc] using hh

/-- Ready-to-use outer noncomplex-control form of the preceding transport. -/
theorem not_complexSL_le_framed_of_not_control (G : Library) (C : UnaryMatrixˣ)
    (hnot : ¬ ThreeWireControlExtension.ComplexControl (PhysicalFlowClosure.physicalLie G 1)) :
    ¬ (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) ℂ →* UnaryMatrixˣ).range ≤
      framedPhysicalGroup G C :=
  not_complexSL_le_framedPhysicalGroup G C (fun h => hnot (physical_complexControl_of_SL G h))

end AmplitudeNorm.CoherentRealFrameRecovery
