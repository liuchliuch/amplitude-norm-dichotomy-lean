import AmplitudeNorm.CoherentControlRecoveryMonomialFrameDensity
import AmplitudeNorm.CoherentMeasurementRecoveryCircuitSource
import AmplitudeNorm.CompactResumeMixedGadget

/-! Literal sequential measurement versus the native mixed-boundary tensor.
Only semantic coordinate changes are used; no frame is assumed available. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentMeasurementRecovery CoherentControl CompactUnary CircuitTensor
open CompactAxis CompactMixedResume

 theorem productOutputContraction_sum {ι : Type*} (n : ℕ)
    (A : Matrix (Bits (n+1)) ι ℂ) (E : Fin n → Bool → ℂ) (y : Bits 1) (x : ι) :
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
    rw [productOutputContraction, ih, sum_bits_cons]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      join, Fin.append_cons, pinRows, Fin.cast_eq_self, Function.comp_id]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    simp only [Function.comp_def, Fin.cast, Fin.eta]
    ring

theorem productOutputContraction_eq_measure (n : ℕ)
    (A : Matrix (Bits (n+1)) (Bits 1) ℂ) (E : Fin n → UnaryEffect) :
    productOutputContraction n A (fun i b => E i Fin.elim0 (fun _ => b)) =
      measureClosedToUnary n A E := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [productOutputContraction, measureClosedToUnary]
    have he : pinRows A (fun b => E 0 Fin.elim0 (fun _ => b)) = measureMatrix A (E 0) := by
      ext y x
      exact (measureMatrix_apply A (E 0) y x).symm
    rw [he]
    exact ih _ _

theorem mul_inputFromVector_apply {n : ℕ} (U : QMatrix (n+1))
    (v : Bits n → ℂ) (y : Bits (n+1)) (x : Bits 1) :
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
    (v (join z w ∘ left n 1) * (1 : QMatrix 1) (join z w ∘ right n 1) x)) = _
  simp only [hl,hr,Matrix.one_apply]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.sum_eq_single x]
  · simp
  · intro w hw hwx
    simp [hwx]
  · simp

theorem measured_unitary_double_sum {n : ℕ} (U : QMatrix (n+1))
    (v : Bits n → ℂ) (E : Fin n → UnaryEffect) (y x : Bits 1) :
    measureClosedToUnary n (U * inputFromVector v) E y x =
      ∑ z : Bits n, ∑ w : Bits n,
        U (join z y) (join w x) * (∏ i, E i Fin.elim0 (fun _ => z i)) * v w := by
  rw [← productOutputContraction_eq_measure, productOutputContraction_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [mul_inputFromVector_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  ring <;> rfl

theorem mixedContract_double_sum {n : ℕ} (U : QMatrix (n+1))
    (I O : Equiv.Perm (Fin (n+1)))
    (v e : Fin n → ℂ × ℂ) (a b : Fin 2) :
    mixedContract U (O (right n 1 0)) (I (right n 1 0))
      (fun p => Sum.elim e v ((otherMixedEquiv I O).symm p)) a b =
    ∑ z : Bits n, ∑ w : Bits n,
      U (join z (unaryFin a) ∘ O.symm) (join w (unaryFin b) ∘ I.symm) *
        (∏ i, if z i then (e i).2 else (e i).1) *
        (∏ i, if w i then (v i).2 else (v i).1) := by
  classical
  unfold mixedContract CompactAxis.boundaryMatrix
  rw [boundaryContract_reindex (otherMixedEquiv I O)]
  simp only [Equiv.symm_apply_apply]
  have hc : (fun z => mixedCoefficients U (O (right n 1 0)) (I (right n 1 0)) a b
      (z ∘ (otherMixedEquiv I O).symm)) =
      (fun z : Fin n ⊕ Fin n → Bool =>
        U (join (fun i => z (.inl i)) (unaryFin a) ∘ O.symm)
          (join (fun i => z (.inr i)) (unaryFin b) ∘ I.symm)) := by
    funext z
    exact mixedCoefficients_order U I O a b z
  rw [hc]
  unfold boundaryContract
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) Bool).symm]
  simp only [Fintype.sum_prod_type, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk,
    Sum.elim_inl, Sum.elim_inr, Fintype.prod_sum_type]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro w hw
  ring <;> rfl

/-- Exact bridge used by generic inversion: the physically contracted ordered
unitary is the original native mixed contraction at the chosen ports. -/
theorem measured_unitary_eq_mixedContract {n : ℕ} (U : QMatrix (n+1))
    (I O : Equiv.Perm (Fin (n+1))) (v e : Fin n → ℂ × ℂ)
    (E : Fin n → UnaryEffect)
    (hE : ∀ i b, E i Fin.elim0 (fun _ => b) = if b then (e i).2 else (e i).1) :
    finUnary (measureClosedToUnary n
      (U.submatrix (fun y => y ∘ O.symm) (fun x => x ∘ I.symm) *
        inputFromVector (fun x => ∏ i, if x i then (v i).2 else (v i).1)) E) =
      mixedContract U (O (right n 1 0)) (I (right n 1 0))
        (fun p => Sum.elim e v ((otherMixedEquiv I O).symm p)) := by
  ext a b
  change measureClosedToUnary n _ E (unaryFin a) (unaryFin b) = _
  rw [measured_unitary_double_sum, mixedContract_double_sum]
  simp only [Matrix.submatrix_apply, hE]

end AmplitudeNorm.CoherentControlRecovery
