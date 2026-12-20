import AmplitudeNorm.CountingSandwich
import AmplitudeNorm.ReversiblePhysicalCompiler

/-! Literal selector Z gates, with their exact diagonal phases. -/
noncomputable section
namespace AmplitudeNorm.CountingPhaseGate
open CountingReferenceGates CircuitUnitarity

theorem lift_diagonal {m n : ℕ} (ports : Fin m ↪ Fin n) (f : Bits m → ℂ) :
    liftMatrix ports (Matrix.diagonal f) = Matrix.diagonal (fun x => f (x ∘ ports)) := by
  classical
  ext y x
  by_cases h : y = x
  · subst y
    simp [liftMatrix, SameOutside]
  · have hnot : ¬ (SameOutside ports y x ∧ y ∘ ports = x ∘ ports) := by
      rintro ⟨hoff,hon⟩
      apply h
      funext i
      by_cases hi : i ∈ Set.range ports
      · obtain ⟨j,rfl⟩ := hi
        exact congrFun hon j
      · exact hoff i hi
    by_cases ho : SameOutside ports y x
    · have hn : y ∘ ports ≠ x ∘ ports := fun k => hnot ⟨ho,k⟩
      simp [liftMatrix, h, ho, hn]
    · simp [liftMatrix, h, ho]

def phaseGate {w : ℕ} (wire : Fin w) : PlacedGate library w :=
  ⟨4, ReversibleBooleanCompiler.onePort wire⟩

theorem phaseGate_matrix {w : ℕ} (wire : Fin w) :
    (phaseGate wire).matrix = Matrix.diagonal (fun x : Bits w => if x wire then (-1 : ℂ) else 1) := by
  rw [placed_eq_lift]
  change liftMatrix (ReversibleBooleanCompiler.onePort wire) phaseZ = _
  rw [phaseZ, lift_diagonal]
  rfl

def optionalPhase {w : ℕ} (wire : Fin w) (enabled : Bool) : Circuit library w :=
  if enabled then [phaseGate wire] else []

theorem optionalPhase_length {w : ℕ} (wire : Fin w) (enabled : Bool) :
    (optionalPhase wire enabled).length = if enabled then 1 else 0 := by
  cases enabled <;> rfl

theorem optionalPhase_eval {w : ℕ} (wire : Fin w) (enabled : Bool) :
    (optionalPhase wire enabled).eval =
      Matrix.diagonal (fun x : Bits w => if enabled && x wire then (-1 : ℂ) else 1) := by
  cases enabled
  · simp [optionalPhase, Matrix.diagonal_one]
  · simp [optionalPhase, Circuit.eval, phaseGate_matrix]

theorem optionalPhase_entry {w : ℕ} (wire : Fin w) (enabled : Bool) (y x : Bits w) :
    (optionalPhase wire enabled).eval y x =
      if y = x then (if enabled && x wire then (-1 : ℂ) else 1) else 0 := by
  classical
  rw [optionalPhase_eval]
  by_cases h : y = x <;> simp [h]

end AmplitudeNorm.CountingPhaseGate
