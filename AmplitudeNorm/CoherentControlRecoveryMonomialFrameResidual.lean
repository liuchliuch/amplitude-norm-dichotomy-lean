import AmplitudeNorm.CoherentControlRecoveryMonomialFrameInputs
import AmplitudeNorm.CoherentMeasurementRecoveryCircuitPencilCoordinatesBase

/-! The selected residual is exactly the actual prepared-source polynomial. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open MvPolynomial CoherentMeasurementRecovery CompactUnary CompactAxis CircuitTensor

def fixedInputResidualHom (n : ℕ) (v : Fin n → ℂ × ℂ) :
    MvPolynomial ((Fin n ⊕ Fin n) × Bool) ℂ →+*
      MvPolynomial (BoundaryVariables Bool n) ℂ :=
  (rename (outputCoordinates n)).toRingHom.comp
    ((specializeBoundariesHom n v).comp (rename (inputFirstCoordinates n)).toRingHom)

@[simp] theorem fixedInputResidualHom_apply (n : ℕ) (v : Fin n → ℂ × ℂ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Bool) ℂ) :
    fixedInputResidualHom n v P = fixedInputResidual n P v := by
  simp [fixedInputResidualHom, fixedInputResidual]

theorem fixedInputResidual_boundaryPolynomial (n : ℕ)
    (A : (Fin n ⊕ Fin n → Bool) → ℂ) (v : Fin n → ℂ × ℂ) :
    fixedInputResidual n (boundaryPolynomial A) v =
      ∑ z : Bits n, ∑ w : Bits n, C (A (Sum.elim z w)) *
        (∏ i, X (boundaryVariable (σ := Bool) n i (z i))) *
        (∏ i, C (if w i then (v i).2 else (v i).1)) := by
  classical
  unfold fixedInputResidual
  rw [← specializeBoundariesHom_apply]
  simp only [boundaryPolynomial, map_sum, map_mul, map_prod, rename_C, rename_X]
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) Bool).symm]
  simp only [Fintype.sum_prod_type, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, inputFirstCoordinates,
    specializeBoundariesHom_C, specializeBoundariesHom_base, specializeBoundariesHom_boundary,
    map_mul, map_prod, rename_C, rename_X, outputCoordinates]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro w hw
  ring <;> rfl

def flatMixedPolynomial {n : ℕ} (U : QMatrix (n+1)) :
    TwoMatrix (MvPolynomial ((Fin n ⊕ Fin n) × Bool) ℂ) :=
  boundaryMatrixPolynomial (fun a b z =>
    U (join (fun i => z (.inl i)) (unaryFin a))
      (join (fun i => z (.inr i)) (unaryFin b)))

theorem flatMixedPolynomial_residual {n : ℕ} (U : QMatrix (n+1))
    (v : Fin n → ℂ × ℂ) (a b : Fin 2) :
    fixedInputResidual n (flatMixedPolynomial U a b) v =
      formalOutput n
        ((U * inputFromVector (fun x => boundaryProductState (fun i => pairState (v i)) x Fin.elim0)).map
          (C : ℂ →+* MvPolynomial Bool ℂ)) (unaryFin a) (unaryFin b) := by
  classical
  have hC (r : ℂ) : baseLift (σ := Bool) n (C r) = C r := rename_C _ r
  rw [flatMixedPolynomial, boundaryMatrixPolynomial, fixedInputResidual_boundaryPolynomial]
  simp only [formalOutput, productOutputContraction_sum_ring, Matrix.map_apply,
    mul_inputFromVector_apply, map_sum, map_mul, hC, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro w hw
  simp only [boundaryProductState, pairState, map_prod, Sum.elim_inl, Sum.elim_inr]
  ring <;> rfl

theorem flatMixedPolynomial_det_residual {n : ℕ} (U : QMatrix (n+1))
    (v : Fin n → ℂ × ℂ) :
    fixedInputResidual n (flatMixedPolynomial U).det v =
      (formalOutput n
        ((U * inputFromVector (fun x => boundaryProductState (fun i => pairState (v i)) x Fin.elim0)).map
          (C : ℂ →+* MvPolynomial Bool ℂ))).det := by
  rw [← fixedInputResidualHom_apply]
  have hm : (flatMixedPolynomial U).map (fixedInputResidualHom n v) =
      (formalOutput n
        ((U * inputFromVector (fun x => boundaryProductState (fun i => pairState (v i)) x Fin.elim0)).map
          (C : ℂ →+* MvPolynomial Bool ℂ))).submatrix unaryFin unaryFin := by
    funext a b
    simpa only [Matrix.map_apply, Matrix.submatrix_apply, fixedInputResidualHom_apply] using flatMixedPolynomial_residual U v a b
  calc
    _ = ((flatMixedPolynomial U).map (fixedInputResidualHom n v)).det :=
      (fixedInputResidualHom n v).map_det _
    _ = _ := by rw [hm, Matrix.det_submatrix_equiv_self]

theorem flatMixedPolynomial_det_degree {n : ℕ} (U : QMatrix (n+1)) :
    ∀ a ∈ (flatMixedPolynomial U).det.support, ∀ i,
      a (i,false)+a (i,true)=2 := by
  intro a ha i
  have hentry (j k : Fin 2) : IsWeightedHomogeneous (pairWeight i) (flatMixedPolynomial U j k) 1 :=
    boundaryPolynomial_weighted _ i
  have h : IsWeightedHomogeneous (pairWeight i) (flatMixedPolynomial U).det 2 := by
    rw [Matrix.det_fin_two]
    exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  simpa only [pairWeight_apply] using h (mem_support_iff.mp ha)

theorem eval_fixedInputResidual (n : ℕ)
    (P : MvPolynomial ((Fin n ⊕ Fin n) × Bool) ℂ)
    (v E : Fin n → ℂ × ℂ) (s : ℂ × ℂ) :
    freeEval s (specializeBoundaries n (fixedInputResidual n P v) E) =
      eval (fun p => if p.2 then (Sum.elim E v p.1).2 else (Sum.elim E v p.1).1) P := by
  let f := (freeEval s).comp ((specializeBoundariesHom n E).comp (fixedInputResidualHom n v))
  have he : f = eval (fun p => if p.2 then (Sum.elim E v p.1).2 else (Sum.elim E v p.1).1) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change freeEval s (specializeBoundariesHom n E
        (rename (outputCoordinates n) (specializeBoundariesHom n v (rename (inputFirstCoordinates n) (C c))))) = _
      simp only [rename_C, specializeBoundariesHom_C, freeEval, eval_C]
    · rintro ⟨i,b⟩
      change freeEval s (specializeBoundariesHom n E
        (rename (outputCoordinates n) (specializeBoundariesHom n v (rename (inputFirstCoordinates n) (X (i,b)))))) = _
      cases i with
      | inl i =>
        simp only [rename_X, inputFirstCoordinates, specializeBoundariesHom_base,
          outputCoordinates, specializeBoundariesHom_boundary, freeEval, eval_C, eval_X, Sum.elim_inl]
      | inr i =>
        simp only [rename_X, inputFirstCoordinates, specializeBoundariesHom_boundary,
          rename_C, specializeBoundariesHom_C, freeEval, eval_C, eval_X, Sum.elim_inr]
  simpa only [f, RingHom.comp_apply, fixedInputResidualHom_apply, specializeBoundariesHom_apply] using DFunLike.congr_fun he P

theorem flatMixedPolynomial_eval {n : ℕ} (U : QMatrix (n+1))
    (v E : Fin n → ℂ × ℂ) :
    (flatMixedPolynomial U).map
      (eval (fun p => if p.2 then (Sum.elim E v p.1).2 else (Sum.elim E v p.1).1)) =
      finUnary (CoherentControl.measureClosedToUnary n
        (U * inputFromVector (fun x => boundaryProductState (fun i => pairState (v i)) x Fin.elim0))
        (fun i => pairEffect (E i))) := by
  classical
  funext a b
  change eval _ (boundaryPolynomial _) = _
  rw [eval_boundaryPolynomial]
  change boundaryContract _ _ = CoherentControl.measureClosedToUnary n _ _ (unaryFin a) (unaryFin b)
  rw [measured_unitary_double_sum]
  unfold boundaryContract
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) Bool).symm]
  simp only [Fintype.sum_prod_type, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, boundaryProductState, pairState, pairEffect]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro w hw
  ring <;> rfl

end AmplitudeNorm.CoherentControlRecovery
