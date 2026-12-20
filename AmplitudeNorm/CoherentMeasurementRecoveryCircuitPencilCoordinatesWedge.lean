import AmplitudeNorm.CoherentMeasurementRecoveryCircuitPencilCoordinates
import AmplitudeNorm.CoherentMeasurementRecoveryCircuitPencilCoordinatesEval

/-! The original native independence witness is exactly the physical pencil wedge. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial CoherentPencilRecovery CoherentReversiblePencilRecovery

theorem literal_orderedCoefficient_branch {m : ℕ} (U : QMatrix (m+2))
    (fixed : Fin m → ℂ × ℂ) (E : Fin (m+1) → ℂ × ℂ)
    (a b c : Bool) (s : ℂ × ℂ) :
    selectedEvaluation (m+1) E s (orderedCoefficient (literalPencilTensor U) fixed a b c) =
      branchAt (m+1) U (Fin.last m) (Fin.snoc fixed (0,0)) E
        (if a then (0,1) else (1,0)) (fun _ => c) (fun _ => b) := by
  let t : ℂ × ℂ := if a then (0,1) else (1,0)
  rw [orderedCoefficient_eval_independent _ _ _ _ _ _ s t]
  have he := congrArg (selectedEvaluation (m+1) E t)
    (formalOutput_literal_pencil U fixed b c)
  have hl := congrFun (congrFun (selectedEvaluation_formalOutput (m+1)
    (unitaryFreeSource U (Fin.last m) (Fin.snoc fixed (0,0))) E t) (fun _ => c)) (fun _ => b)
  change selectedEvaluation (m+1) E t
    (formalOutput (m+1) (unitaryFreeSource U (Fin.last m) (Fin.snoc fixed (0,0)))
      (fun _ => c) (fun _ => b)) =
      branchAt (m+1) U (Fin.last m) (Fin.snoc fixed (0,0)) E t (fun _ => c) (fun _ => b) at hl
  rw [hl] at he
  simp only [map_add, map_mul, selectedEvaluation_base (m+1) E t] at he
  cases a <;> simp [t] at he ⊢ <;> exact he.symm

/-- Input/output order is explicit: tensor (input,output) becomes matrix (row,column). -/
theorem literal_independenceMinor_residual_eval {m : ℕ} (U : QMatrix (m+2))
    (fixed : Fin m → ℂ × ℂ) (z w : Bool × Bool)
    (E : Fin (m+1) → ℂ × ℂ) (s : ℂ × ℂ) :
    freeEval s (specializeBoundaries (m+1)
      (specializeBoundaries m (rename (witnessCoordinates m)
        (independenceMinor (literalPencilTensor U) z w)) fixed) E) =
      coefficientWedge
        (branchAt (m+1) U (Fin.last m) (Fin.snoc fixed (0,0)) E (1,0))
        (branchAt (m+1) U (Fin.last m) (Fin.snoc fixed (0,0)) E (0,1))
        ((fun _ => z.2),(fun _ => z.1)) ((fun _ => w.2),(fun _ => w.1)) := by
  rw [← selectedEvaluation_apply]
  rw [independenceMinor_residual]
  simp only [map_sub, map_mul, literal_orderedCoefficient_branch U fixed E, coefficientWedge,
    Bool.false_eq_true, ↓reduceIte]

end AmplitudeNorm.CoherentMeasurementRecovery
