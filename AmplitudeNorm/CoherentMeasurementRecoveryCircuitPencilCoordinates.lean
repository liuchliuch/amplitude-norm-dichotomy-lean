import AmplitudeNorm.CoherentMeasurementRecoveryCircuitPencilCoordinatesBase
/-! Exact polynomial substitutions for ordered pencil boundaries. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial CompactUnary CoherentPencilRecovery CoherentReversiblePencilRecovery CircuitTensor

def snocBitsEquiv (m : ℕ) : (Bits m × Bool) ≃ Bits (m+1) where
  toFun p := Fin.snoc p.1 p.2
  invFun x := (fun i => x i.castSucc, x (Fin.last m))
  left_inv p := by simp
  right_inv x := by
    funext i
    exact Fin.lastCases (by simp) (fun j => by simp) i

/-- Literal ordered source: the free input is the penultimate input wire. -/
def literalPencilTensor {m : ℕ} (U : QMatrix (m+2))
    (a b c : Bool) (s : (Fin (m+1) ⊕ Fin m) → Bool) : ℂ :=
  U (join (n := m+1) (m := 1) (fun i : Fin (m+1) => s (.inl i)) (fun _ : Fin 1 => c))
    (join (n := m+1) (m := 1) (Fin.snoc (fun i : Fin m => s (.inr i)) a) (fun _ : Fin 1 => b))

/-- Polynomial coefficients of the actual source, before any outputs are chosen. -/
theorem formalOutput_literal_pencil {m : ℕ} (U : QMatrix (m+2))
    (fixed : Fin m → ℂ × ℂ) (b c : Bool) :
    formalOutput (m+1) (unitaryFreeSource U (Fin.last m) (Fin.snoc fixed (0,0)))
      (fun _ => c) (fun _ => b) =
      X (baseVariable (m+1) false) * orderedCoefficient (literalPencilTensor U) fixed false b c +
      X (baseVariable (m+1) true) * orderedCoefficient (literalPencilTensor U) fixed true b c := by
  classical
  rw [formalOutput_unitary_double_sum, orderedCoefficient_double_sum,
    orderedCoefficient_double_sum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  rw [← (snocBitsEquiv m).sum_comp, Fintype.sum_prod_type]
  simp only [snocBitsEquiv, Equiv.coe_fn_mk, Fintype.sum_bool,
    Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.castSucc_ne_last, ite_false, ite_true]
  apply Finset.sum_congr rfl
  intro w hw
  simp only [literalPencilTensor, Sum.elim_inl, Sum.elim_inr]
  ring

def orderedPencilEntry {m : ℕ}
    (v : Bool → Bool → Bool → ((Fin (m+1) ⊕ Fin m) → Bool) → ℂ)
    (fixed : Fin m → ℂ × ℂ) (b c : Bool) :
    MvPolynomial (BoundaryVariables Bool (m+1)) ℂ :=
  specializeBoundaries m (rename (pencilCoordinates m)
    (boundaryPolynomial (tensorSlices (ternarySecondThird v) b c))) fixed

def unitBoolEquiv : (Unit → Bool) ≃ Bool where
  toFun f := f ()
  invFun b := fun _ => b
  left_inv f := by funext u; cases u; rfl
  right_inv b := rfl

theorem orderedPencilEntry_coefficients {m : ℕ}
    (v : Bool → Bool → Bool → ((Fin (m+1) ⊕ Fin m) → Bool) → ℂ)
    (fixed : Fin m → ℂ × ℂ) (b c : Bool) :
    orderedPencilEntry v fixed b c =
      X (baseVariable (m+1) false) * orderedCoefficient v fixed false b c +
      X (baseVariable (m+1) true) * orderedCoefficient v fixed true b c := by
  classical
  unfold orderedPencilEntry orderedCoefficient
  simp only [← specializeBoundariesHom_apply, boundaryPolynomial,
    map_sum, map_mul, map_prod, rename_C, rename_X, specializeBoundariesHom_C]
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow Unit (Fin (m+1) ⊕ Fin m) Bool).symm]
  simp only [Fintype.sum_prod_type, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique,
    pencilCoordinates_free, specializeBoundariesHom_base,
    tensorSlices, ternarySecondThird, retainedBits, ite_false, ite_true]
  rw [← unitBoolEquiv.symm.sum_comp]
  simp only [unitBoolEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_bool]
  simp only [Finset.mul_sum]
  have hf (u : Unit) (a : Bool) : (specializeBoundariesHom m fixed)
      (X (pencilCoordinates m (.inl u,a))) = X (baseVariable (m+1) a) := by
    cases u
    rw [pencilCoordinates_free, specializeBoundariesHom_base]
  have ho (i : Fin (m+1)) (a : Bool) : (specializeBoundariesHom m fixed)
      (X (pencilCoordinates m (.inr (.inl i),a))) = X (boundaryVariable (m+1) i a) := by
    rw [pencilCoordinates_output, specializeBoundariesHom_base]
  have hi (i : Fin m) (a : Bool) : (specializeBoundariesHom m fixed)
      (X (pencilCoordinates m (.inr (.inr i),a))) = C (if a then (fixed i).2 else (fixed i).1) := by
    rw [pencilCoordinates_input, specializeBoundariesHom_boundary]
  simp only [ho, hi, uniqueElim, Bool.false_eq_true, ↓reduceIte, hf,
    pencilCoordinates_output, pencilCoordinates_input,
    witnessCoordinates_output, witnessCoordinates_input,
    specializeBoundariesHom_base, specializeBoundariesHom_boundary]
  apply (add_comm _ _).trans
  refine congrArg₂ (· + ·) ?_ ?_ <;> apply Finset.sum_congr rfl <;> intro x hx
  all_goals ring

 theorem orderedPencilEntry_literal {m : ℕ} (U : QMatrix (m+2))
    (fixed : Fin m → ℂ × ℂ) (b c : Bool) :
    orderedPencilEntry (literalPencilTensor U) fixed b c =
      formalOutput (m+1) (unitaryFreeSource U (Fin.last m) (Fin.snoc fixed (0,0)))
        (fun _ => c) (fun _ => b) := by
  rw [orderedPencilEntry_coefficients, formalOutput_literal_pencil]

theorem literal_determinant_residual {m : ℕ} (U : QMatrix (m+2))
    (fixed : Fin m → ℂ × ℂ) :
    specializeBoundaries m (rename (pencilCoordinates m)
      (boundaryDet (tensorSlices (ternarySecondThird (literalPencilTensor U))))) fixed =
    (formalOutput (m+1) (unitaryFreeSource U (Fin.last m) (Fin.snoc fixed (0,0)))).det := by
  let φ := (specializeBoundariesHom m fixed).comp (rename (R := ℂ) (pencilCoordinates m)).toRingHom
  rw [← specializeBoundariesHom_apply]
  change φ (boundaryDet _) = _
  rw [boundaryDet, map_sub, map_mul, map_mul]
  have hp (b c : Bool) : φ (CompactUnary.boundaryPolynomial
      (tensorSlices (ternarySecondThird (literalPencilTensor U)) b c)) =
      orderedPencilEntry (literalPencilTensor U) fixed b c := by
    exact specializeBoundariesHom_apply m fixed _
  rw [hp, hp, hp, hp]
  simp only [orderedPencilEntry_literal]
  rw [← Matrix.det_submatrix_equiv_self unaryFin, Matrix.det_fin_two]
  change _ = _ * _ - _ * _
  congr 1
  exact mul_comm _ _

end AmplitudeNorm.CoherentMeasurementRecovery
