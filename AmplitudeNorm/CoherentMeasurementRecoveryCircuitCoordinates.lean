import AmplitudeNorm.CoherentMeasurementRecoveryCircuitUnitary
import AmplitudeNorm.CompactResumeMixedGadget

/-! Explicit flat coordinates for the recursive measurement variable ring. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial CircuitTensor CompactAxis CompactMixedResume CompactUnary

def flattenBoundary {σ : Type*} : (n : ℕ) → BoundaryVariables σ n → (Fin n × Bool) ⊕ σ
  | 0, x => .inr x
  | n+1, .inl b => .inl (0,b)
  | n+1, .inr x => match flattenBoundary n x with
    | .inl (i,b) => .inl (i.succ,b)
    | .inr s => .inr s

def unflattenBoundary {σ : Type*} (n : ℕ) : (Fin n × Bool) ⊕ σ → BoundaryVariables σ n
  | .inl (i,b) => boundaryVariable n i b
  | .inr s => baseVariable n s

@[simp] theorem flattenBoundary_boundary {σ : Type*} (n : ℕ) (i : Fin n) (b : Bool) :
    flattenBoundary n (boundaryVariable (σ := σ) n i b) = .inl (i,b) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [boundaryVariable, flattenBoundary, ih]

@[simp] theorem flattenBoundary_base {σ : Type*} (n : ℕ) (s : σ) :
    flattenBoundary n (baseVariable n s) = .inr s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [baseVariable, flattenBoundary, ih]

def boundaryCoordinates (σ : Type*) (n : ℕ) : BoundaryVariables σ n ≃ (Fin n × Bool) ⊕ σ where
  toFun := flattenBoundary n
  invFun := unflattenBoundary n
  left_inv := by
    intro x
    induction n with
    | zero => rfl
    | succ n ih =>
      rcases x with b | x
      · rfl
      · have h := ih x
        unfold flattenBoundary
        cases he : flattenBoundary n x with
        | inl p =>
          rcases p with ⟨i,b⟩
          simpa [he, unflattenBoundary, boundaryVariable] using congrArg (Sum.inr (α := Bool)) h
        | inr s =>
          simpa [he, unflattenBoundary, baseVariable] using congrArg (Sum.inr (α := Bool)) h
  right_inv := by
    intro x
    rcases x with ⟨i,b⟩ | s
    · exact flattenBoundary_boundary n i b
    · exact flattenBoundary_base n s

@[simp] theorem boundaryCoordinates_boundary {σ : Type*} (n : ℕ) (i : Fin n) (b : Bool) :
    boundaryCoordinates σ n (boundaryVariable n i b) = .inl (i,b) := flattenBoundary_boundary n i b
@[simp] theorem boundaryCoordinates_base {σ : Type*} (n : ℕ) (s : σ) :
    boundaryCoordinates σ n (baseVariable n s) = .inr s := flattenBoundary_base n s

variable {R : Type*} [CommRing R]
theorem sum_bits_cons_ring {n : ℕ} (f : Bits (n+1) → R) :
    ∑ x, f x = (∑ x, f (Fin.cons false x)) + ∑ x, f (Fin.cons true x) := by
  rw [← (consEquiv n).sum_comp]
  simp only [Fintype.sum_prod_type, consEquiv, Equiv.coe_fn_mk, Fintype.sum_bool]
  exact add_comm _ _

 theorem productOutputContraction_sum_ring {ι : Type*} (n : ℕ)
    (A : Matrix (Bits (n+1)) ι R) (E : Fin n → Bool → R) (y : Bits 1) (x : ι) :
    productOutputContraction n A E y x =
      ∑ z : Bits n, (∏ i, E i (z i)) * A (join z y) x := by
  induction n with
  | zero =>
    have he (z : Bits 0) : join z y = y := by
      funext i
      fin_cases i
      rfl
    simp [productOutputContraction, he]
  | succ n ih =>
    rw [productOutputContraction, ih, sum_bits_cons_ring]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      join, Fin.append_cons, pinRows, Fin.cast_eq_self, Function.comp_id]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    simp only [Function.comp_def, Fin.cast, Fin.eta]
    ring

theorem mul_inputFromVector_apply_ring {n : ℕ} (U : Matrix (Bits (n+1)) (Bits (n+1)) R)
    (v : Bits n → R) (y : Bits (n+1)) (x : Bits 1) :
    (U * inputFromVector v) y x = ∑ z : Bits n, U y (join z x) * v z := by
  classical
  rw [Matrix.mul_apply, ← Equiv.sum_comp (splitBoundaryEquiv (Equiv.refl (Fin (n+1))))]
  rw [Fintype.sum_prod_type]
  have hl (z : Bits n) (w : Bits 1) : join z w ∘ left n 1 = z := by
    funext i
    simp [Function.comp_def, join, left]
  have hr (z : Bits n) (w : Bits 1) : join z w ∘ right n 1 = w := by
    funext i
    simp [Function.comp_def, join, right]
  change (∑ z : Bits n, ∑ w : Bits 1, U y (join z w) *
    (v (join z w ∘ left n 1) * (1 : Matrix (Bits 1) (Bits 1) R) (join z w ∘ right n 1) x)) = _
  simp only [hl,hr,Matrix.one_apply]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.sum_eq_single x]
  · simp
  · intro w hw hwx
    simp [hwx]
  · simp


/-- Exact polynomial double sum, with free input coordinates still indeterminates. -/
theorem formalOutput_unitary_double_sum {n : ℕ} (U : QMatrix (n+1))
    (k : Fin n) (fixed : Fin n → ℂ × ℂ) (y x : Bits 1) :
    formalOutput n (unitaryFreeSource U k fixed) y x =
      ∑ z : Bits n, ∑ w : Bits n,
        C (U (join z y) (join w x)) *
        (∏ i, X (boundaryVariable (σ := Bool) n i (z i))) *
        (∏ i, if i=k then X (baseVariable n (w i))
          else C (if w i then (fixed i).2 else (fixed i).1)) := by
  classical
  unfold formalOutput
  rw [productOutputContraction_sum_ring]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [Matrix.map_apply, unitaryFreeSource]
  rw [mul_inputFromVector_apply_ring]
  simp only [map_sum, map_mul, Matrix.map_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  have hv : baseLift n (freeProductVector k fixed w) =
      ∏ i, if i=k then X (baseVariable n (w i))
        else C (if w i then (fixed i).2 else (fixed i).1) := by
    unfold freeProductVector
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i hi
    split_ifs <;> simp [baseLift]
  rw [hv]
  simp only [baseLift, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C]
  ring

/-- Flattening changes only variable names, not the actual contraction. -/
theorem formalOutput_unitary_flat_double_sum {n : ℕ} (U : QMatrix (n+1))
    (k : Fin n) (fixed : Fin n → ℂ × ℂ) (y x : Bits 1) :
    rename (boundaryCoordinates Bool n) (formalOutput n (unitaryFreeSource U k fixed) y x) =
      ∑ z : Bits n, ∑ w : Bits n,
        C (U (join z y) (join w x)) *
        (∏ i, X (Sum.inl (i,z i))) *
        (∏ i, if i=k then X (Sum.inr (w i))
          else C (if w i then (fixed i).2 else (fixed i).1)) := by
  classical
  rw [formalOutput_unitary_double_sum]
  simp only [map_sum, map_mul, map_prod, rename_C, rename_X, boundaryCoordinates_boundary]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro w hw
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  split_ifs <;> simp

/-- Rename into flat coordinates and back without any loss of coefficients. -/
theorem rename_boundaryCoordinates_inverse {σ : Type*} (n : ℕ)
    (P : MvPolynomial (BoundaryVariables σ n) ℂ) :
    rename (boundaryCoordinates σ n).symm (rename (boundaryCoordinates σ n) P) = P := by
  rw [rename_rename]
  simp

theorem rename_boundaryCoordinates_ne_zero {σ : Type*} (n : ℕ)
    (P : MvPolynomial (BoundaryVariables σ n) ℂ) :
    rename (boundaryCoordinates σ n) P ≠ 0 ↔ P ≠ 0 := by
  constructor
  · intro h hp
    exact h (by simp [hp])
  · intro h hp
    apply h
    rw [← rename_boundaryCoordinates_inverse n P, hp, map_zero]

/-- Determinants commute with the same coordinate adapter used for witnesses. -/
theorem rename_formalOutput_det {σ : Type*} (n : ℕ)
    (A : Matrix (Bits (n+1)) (Bits 1) (MvPolynomial σ ℂ)) :
    rename (boundaryCoordinates σ n) (formalOutput n A).det =
      ((formalOutput n A).map (rename (boundaryCoordinates σ n))).det := by
  exact (rename (R := ℂ) (boundaryCoordinates σ n)).toRingHom.map_det _

end AmplitudeNorm.CoherentMeasurementRecovery
