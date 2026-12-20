import AmplitudeNorm.CoherentRealFrameRecoveryCompiler
import AmplitudeNorm.CoherentRealFrameRecoveryTransitivity
import AmplitudeNorm.CoherentRealFrameRecoveryControl
import AmplitudeNorm.CoherentUnaryLieRecoveryRealCoordinateBridge

/-! Assembly of the original generic reversible pencil, explicit open orbit,
real SL transitivity, and algebraic common-frame recovery. -/
noncomputable section
namespace AmplitudeNorm.CoherentRealFrameRecovery
open Matrix CoherentUnaryLieResume CoherentUnaryLieRecovery
open CoherentReversiblePencilRecovery CoherentMeasurementRecovery CoherentControl

/-- Original physical pencil + actual framed closure invariance gives exact
circle equality. Every exceptional parameter and coordinate transformation is
handled by the original witness bridge. -/
theorem real_circle_eq_of_original_pencil {G : Library} {n : ℕ} {W : QMatrix n}
    (P : ReversiblePencilWitness G W) (C : UnaryMatrixˣ)
    (R : Set (Fin 2 → ℂ))
    (hzero : (0 : Fin 2 → ℂ)∈R)
    (hscale : ∀ v∈R, ∀ c : ℂ, c≠0 → c • v∈R)
    (haction : ∀ g : SpecialLinearGroup (Fin 2) ℝ, ∀ v∈R,
      ((g : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal).mulVec v∈R)
    (hanchor : ∃ v∈R,v≠0)
    (hprep : ∀ z : ℂ, ![1,z]∈R →
      pairState (((C : UnaryMatrix).mulVec ![1,z]) 0,((C : UnaryMatrix).mulVec ![1,z]) 1) ∈
        rectangularClosure G 0 1)
    (hclosed : IsClosed ((physicalUnaryGroup G).map (MulAut.conj C⁻¹).toMonoidHom : Set UnaryMatrixˣ))
    (hSL : (RealComplexControlIntegration.realSLtoComplexGL (ι := Fin 2)).range ≤
      (physicalUnaryGroup G).map (MulAut.conj C⁻¹).toMonoidHom)
    (hnot : ¬ (Matrix.SpecialLinearGroup.toGL :
      SpecialLinearGroup (Fin 2) ℂ →* UnaryMatrixˣ).range ≤
        (physicalUnaryGroup G).map (MulAut.conj C⁻¹).toMonoidHom) :
    ∀ v, v∈R ↔ ProjectivelyRealVector v := by
  obtain ⟨A,B,hind,E,hE,hmem⟩ := framedPencil_chart P C
  apply real_circle_eq_of_affine_exclusion R hzero hscale haction hanchor
  exact nonreal_affine_excluded_by_pencil R hscale haction _ hclosed hSL hnot A B hind E hE
    (fun z hz => hmem z (hprep z hz))

/-- Projective reality is invariant under a mere reindexing of coordinates. -/
theorem projectivelyRealVector_reindex_iff {ι κ : Type*} (e : ι ≃ κ) (v : κ → ℂ) :
    ProjectivelyRealVector (fun i => v (e i)) ↔ ProjectivelyRealVector v := by
  constructor
  · rintro ⟨c,hc,hr⟩
    exact ⟨c,hc,fun k => by simpa using hr (e.symm k)⟩
  · rintro ⟨c,hc,hr⟩
    exact ⟨c,hc,fun i => hr (e i)⟩

/-- The finitary vector coordinates of a literal unary preparation. -/
def unaryStateVector (v : UnaryState) : Fin 2 → ℂ :=
  fun i => v (unaryIndex i) Fin.elim0

theorem pairState_unaryStateVector (v : UnaryState) :
    pairState (unaryStateVector v 0,unaryStateVector v 1)=v := by
  ext x z
  have hx : x=(fun _ => x 0) := by ext i; exact congrArg x (Subsingleton.elim _ _)
  have hz : z=Fin.elim0 := Subsingleton.elim _ _
  rw [hx,hz]
  cases h : x 0 <;> rfl

/-- Fin2 and Bool matrix-vector coordinates agree exactly under boolFrame. -/
theorem boolFrame_mulVec (U : UnaryMatrix) (v : UnaryState) :
    (boolFrame U).mulVec (fun b => v (fun _ => b) Fin.elim0)=
      fun b => (U.mulVec (unaryStateVector v)) (finTwoEquiv.symm b) := by
  ext b
  simp only [Matrix.mulVec,dotProduct]
  rw [← finTwoEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp [boolFrame,unaryStateVector,unaryIndex]

/-- A framed closure expressed using C=U† produces exactly the Bool semantic
circle required by the native/control endpoint. -/
theorem semantic_circle_of_framed_closure
    {G : Library} (U : UnaryMatrix) (hU : U.conjTranspose*U=1)
    (hcircle : ∀ w : Fin 2 → ℂ,
      pairState ((U.conjTranspose.mulVec w) 0,(U.conjTranspose.mulVec w) 1) ∈
        rectangularClosure G 0 1 ↔ ProjectivelyRealVector w) :
    ∀ v : UnaryState, v∈rectangularClosure G 0 1 ↔
      ProjectivelyRealVector ((boolFrame U).mulVec (fun b => v (fun _ => b) Fin.elim0)) := by
  intro v
  have hh := hcircle (U.mulVec (unaryStateVector v))
  rw [Matrix.mulVec_mulVec,hU,Matrix.one_mulVec,pairState_unaryStateVector] at hh
  rw [boolFrame_mulVec]
  exact hh.trans (projectivelyRealVector_reindex_iff finTwoEquiv.symm _).symm

end AmplitudeNorm.CoherentRealFrameRecovery
