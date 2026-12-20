import AmplitudeNorm.CoherentUnaryLieRecoveryControlBridge
import AmplitudeNorm.CoherentControlResumeTransitionLines

/-! Exact transport of a semantic real-form frame to the Bool unary coordinates
used by the circle and algebraic native-frame argument. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume

def boolFrame (U : UnaryMatrix) : Matrix Bool Bool ℂ :=
  U.submatrix finTwoEquiv.symm finTwoEquiv.symm

theorem boolFrame_unitary (U : UnaryMatrix) (hl : U.conjTranspose * U = 1)
    (hr : U * U.conjTranspose = 1) :
    (boolFrame U).conjTranspose * boolFrame U = 1 ∧
      boolFrame U * (boolFrame U).conjTranspose = 1 := by
  let e := Matrix.reindexAlgEquiv ℝ ℂ finTwoEquiv
  constructor
  · change e U.conjTranspose * e U = 1
    rw [← map_mul,hl,map_one]
  · change e U * e U.conjTranspose = 1
    rw [← map_mul,hr,map_one]

theorem boolUnary_unaryToPhysical (N : UnaryMatrix) :
    CoherentControl.boolUnary (unaryToPhysical N) = boolFrame N := by
  rfl

theorem boolFrame_mul (U V : UnaryMatrix) : boolFrame (U*V) = boolFrame U * boolFrame V :=
  (Matrix.reindexAlgEquiv ℝ ℂ finTwoEquiv).map_mul U V

theorem boolFrame_adjoint (U : UnaryMatrix) : boolFrame U.conjTranspose = (boolFrame U).conjTranspose := rfl

/-- The semantic real-form witness supplies the actual Bits 1 real-control
premise consumed by the algebraic diagonal/native-reality theorem. -/
theorem unitaryRealForm_bool_control (G : Library) (U : UnaryMatrix)
    (hreal : ∀ M : UnaryMatrix, M ∈ physicalUnaryLie G ↔ M.trace = 0 ∧
      ∀ i j, ((U * M * U.conjTranspose) i j).im = 0) :
    ∀ M : QMatrix 1, M.trace = 0 →
      (∀ i j, ((boolFrame U * CoherentControl.boolUnary M * (boolFrame U).conjTranspose) i j).im = 0) →
      M ∈ PhysicalFlowClosure.physicalLie G 1 := by
  intro M ht hentries
  let N := unaryToPhysical.symm M
  have hN : N.trace = 0 := by
    rw [← unaryToPhysical_trace N]
    simpa [N] using ht
  have hb : CoherentControl.boolUnary M = boolFrame N := by
    rw [← boolUnary_unaryToPhysical]
    simp [N]
  have hNM : N ∈ physicalUnaryLie G := by
    apply (hreal N).mpr
    refine ⟨hN,?_⟩
    intro i j
    have hh := hentries (finTwoEquiv i) (finTwoEquiv j)
    rw [hb,← boolFrame_adjoint,← boolFrame_mul,← boolFrame_mul] at hh
    simpa [boolFrame] using hh
  simpa [N] using ((mem_physicalUnaryLie G N).mp hNM).1

end AmplitudeNorm.CoherentUnaryLieRecovery
