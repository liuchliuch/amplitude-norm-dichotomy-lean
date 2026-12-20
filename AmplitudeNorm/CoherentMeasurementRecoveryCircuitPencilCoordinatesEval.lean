import AmplitudeNorm.CoherentMeasurementRecoveryCircuitPencilCoordinatesBase
import AmplitudeNorm.CoherentReversiblePencilRecoveryEndpoint

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial CoherentControl CoherentReversiblePencilRecovery

def selectedEvaluation (n : ℕ) (E : Fin n → ℂ × ℂ) (s : ℂ × ℂ) :
    MvPolynomial (BoundaryVariables Bool n) ℂ →+* ℂ :=
  (freeEval s).comp (specializeBoundariesHom n E)

@[simp] theorem selectedEvaluation_apply (n : ℕ) (E : Fin n → ℂ × ℂ)
    (s : ℂ × ℂ) (P : MvPolynomial (BoundaryVariables Bool n) ℂ) :
    selectedEvaluation n E s P = freeEval s (specializeBoundaries n P E) := by
  exact congrArg (freeEval s) (specializeBoundariesHom_apply n E P)

@[simp] theorem selectedEvaluation_C (n : ℕ) (E : Fin n → ℂ × ℂ)
    (s : ℂ × ℂ) (c : ℂ) : selectedEvaluation n E s (C c) = c := by
  change freeEval s (specializeBoundariesHom n E (C c)) = c
  rw [specializeBoundariesHom_C]
  simp [freeEval]

@[simp] theorem selectedEvaluation_boundary (n : ℕ) (E : Fin n → ℂ × ℂ)
    (s : ℂ × ℂ) (i : Fin n) (b : Bool) :
    selectedEvaluation n E s (X (boundaryVariable n i b)) = if b then (E i).2 else (E i).1 := by
  change freeEval s (specializeBoundariesHom n E (X (boundaryVariable n i b))) = _
  rw [specializeBoundariesHom_boundary]
  simp [freeEval]

@[simp] theorem selectedEvaluation_base (n : ℕ) (E : Fin n → ℂ × ℂ)
    (s : ℂ × ℂ) (b : Bool) :
    selectedEvaluation n E s (X (baseVariable n b)) = if b then s.2 else s.1 := by
  change freeEval s (specializeBoundariesHom n E (X (baseVariable n b))) = _
  rw [specializeBoundariesHom_base]
  simp [freeEval]

theorem selectedEvaluation_baseLift (n : ℕ) (E : Fin n → ℂ × ℂ)
    (s : ℂ × ℂ) (P : MvPolynomial Bool ℂ) :
    selectedEvaluation n E s (baseLift n P) = freeEval s P := by
  have he : (selectedEvaluation n E s).comp (baseLift n) = freeEval s := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, baseLift, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, rename_C, selectedEvaluation_C]
      simp [freeEval]
    · intro b
      simp only [RingHom.comp_apply, baseLift, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, rename_X, selectedEvaluation_base]
      simp [freeEval]
  exact DFunLike.congr_fun he P

theorem selectedEvaluation_formalOutput (n : ℕ)
    (A : Matrix (Bits (n+1)) (Bits 1) (MvPolynomial Bool ℂ))
    (E : Fin n → ℂ × ℂ) (s : ℂ × ℂ) :
    (formalOutput n A).map (selectedEvaluation n E s) =
      measureClosedToUnary n (A.map (freeEval s)) (fun i => pairEffect (E i)) := by
  unfold formalOutput
  rw [map_productOutputContraction]
  have ha : (A.map (baseLift n)).map (selectedEvaluation n E s) = A.map (freeEval s) := by
    funext y x
    exact selectedEvaluation_baseLift n E s (A y x)
  rw [ha]
  simp only [selectedEvaluation_boundary]
  exact CoherentControlRecovery.productOutputContraction_eq_measure n _ (fun i => pairEffect (E i))

theorem orderedCoefficient_eval_independent {m : ℕ}
    (v : Bool → Bool → Bool → ((Fin (m+1) ⊕ Fin m) → Bool) → ℂ)
    (fixed : Fin m → ℂ × ℂ) (E : Fin (m+1) → ℂ × ℂ)
    (a b c : Bool) (s t : ℂ × ℂ) :
    selectedEvaluation (m+1) E s (orderedCoefficient v fixed a b c) =
      selectedEvaluation (m+1) E t (orderedCoefficient v fixed a b c) := by
  rw [orderedCoefficient_double_sum]
  simp only [map_sum, map_mul, map_prod, selectedEvaluation_C (m+1) E s, selectedEvaluation_C (m+1) E t,
    selectedEvaluation_boundary (m+1) E s, selectedEvaluation_boundary (m+1) E t]

end AmplitudeNorm.CoherentMeasurementRecovery
