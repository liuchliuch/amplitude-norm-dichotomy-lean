import AmplitudeNorm.CoherentMeasurementRecoveryCircuitCoordinates
import AmplitudeNorm.CoherentReversiblePencilRecoveryCoordinates
import AmplitudeNorm.CoherentPencilRecoveryWitness

/-! Exact polynomial substitutions for ordered pencil boundaries. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial CompactUnary CoherentPencilRecovery CoherentReversiblePencilRecovery CircuitTensor

/-- All selected inputs are specialized by one ring homomorphism. -/
def specializeBoundariesHom {σ : Type*} : (n : ℕ) → (Fin n → ℂ × ℂ) →
    MvPolynomial (BoundaryVariables σ n) ℂ →+* MvPolynomial σ ℂ
  | 0, _ => RingHom.id _
  | n+1, E => (specializeBoundariesHom n (fun i => E i.succ)).comp (specializePairHom (E 0))

@[simp] theorem specializeBoundariesHom_apply {σ : Type*} (n : ℕ)
    (E : Fin n → ℂ × ℂ) (P : MvPolynomial (BoundaryVariables σ n) ℂ) :
    specializeBoundariesHom n E P = specializeBoundaries n P E := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih _ _

@[simp] theorem specializeBoundariesHom_C {σ : Type*} (n : ℕ)
    (E : Fin n → ℂ × ℂ) (c : ℂ) :
    specializeBoundariesHom (σ := σ) n E (C c) = C c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change specializeBoundariesHom n _ (specializePairHom (E 0) (C c)) = _
    rw [specializePairHom_C, ih]

@[simp] theorem specializeBoundariesHom_boundary {σ : Type*} (n : ℕ)
    (E : Fin n → ℂ × ℂ) (i : Fin n) (b : Bool) :
    specializeBoundariesHom (σ := σ) n E (X (boundaryVariable n i b)) =
      C (if b then (E i).2 else (E i).1) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change specializeBoundariesHom n _ (specializePairHom (E 0) (X (.inl b))) = _
      rw [specializePairHom_X_left, specializeBoundariesHom_C]
    · change specializeBoundariesHom n _ (specializePairHom (E 0) (X (.inr (boundaryVariable n j b)))) = _
      rw [specializePairHom_X_right, ih]

@[simp] theorem specializeBoundariesHom_base {σ : Type*} (n : ℕ)
    (E : Fin n → ℂ × ℂ) (s : σ) :
    specializeBoundariesHom n E (X (baseVariable n s)) = X s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change specializeBoundariesHom n _ (specializePairHom (E 0) (X (.inr (baseVariable n s)))) = _
    rw [specializePairHom_X_right, ih]

/-- Residual coefficient of a fixed free/input/output bit triple. -/
def orderedCoefficient {m : ℕ}
    (v : Bool → Bool → Bool → ((Fin (m+1) ⊕ Fin m) → Bool) → ℂ)
    (fixed : Fin m → ℂ × ℂ) (a b c : Bool) :
    MvPolynomial (BoundaryVariables Bool (m+1)) ℂ :=
  specializeBoundaries m (rename (witnessCoordinates m) (boundaryPolynomial (v a b c))) fixed

theorem orderedCoefficient_double_sum {m : ℕ}
    (v : Bool → Bool → Bool → ((Fin (m+1) ⊕ Fin m) → Bool) → ℂ)
    (fixed : Fin m → ℂ × ℂ) (a b c : Bool) :
    orderedCoefficient v fixed a b c =
      ∑ z : Bits (m+1), ∑ w : Bits m,
        C (v a b c (Sum.elim z w)) *
        (∏ i, X (boundaryVariable (σ := Bool) (m+1) i (z i))) *
        (∏ i, C (if w i then (fixed i).2 else (fixed i).1)) := by
  classical
  unfold orderedCoefficient
  rw [← specializeBoundariesHom_apply]
  simp only [boundaryPolynomial, map_sum, map_mul, map_prod, rename_C, rename_X]
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin (m+1)) (Fin m) Bool).symm]
  simp only [Fintype.sum_prod_type, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    witnessCoordinates_output, witnessCoordinates_input,
    specializeBoundariesHom_C, specializeBoundariesHom_base, specializeBoundariesHom_boundary]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro w hw
  ring

/-- The native W uses the very same four coefficient residuals, not a new witness. -/
theorem independenceMinor_residual {m : ℕ}
    (v : Bool → Bool → Bool → ((Fin (m+1) ⊕ Fin m) → Bool) → ℂ)
    (fixed : Fin m → ℂ × ℂ) (z w : Bool × Bool) :
    specializeBoundaries m (rename (witnessCoordinates m) (independenceMinor v z w)) fixed =
      orderedCoefficient v fixed false z.1 z.2 * orderedCoefficient v fixed true w.1 w.2 -
      orderedCoefficient v fixed true z.1 z.2 * orderedCoefficient v fixed false w.1 w.2 := by
  simp only [independenceMinor, map_sub, map_mul, ← specializeBoundariesHom_apply,
    map_sub, map_mul, orderedCoefficient]


end AmplitudeNorm.CoherentMeasurementRecovery
