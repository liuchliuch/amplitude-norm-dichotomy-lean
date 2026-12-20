import AmplitudeNorm.CoherentMeasurementRecoveryCircuitUnitary
import AmplitudeNorm.CoherentControlRecoveryMonomialFrameContractions

/-! Exact linearity of the actual selected unary branch in its free input. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentReversiblePencilRecovery
open MvPolynomial CoherentMeasurementRecovery CoherentControl

 theorem free_eval_linear (P : MvPolynomial Bool ℂ) (hP : FreeHomogeneous P 1)
    (s : ℂ × ℂ) :
    freeEval s P = s.1 * freeEval (1,0) P + s.2 * freeEval (0,1) P := by
  have he (v : ℂ × ℂ) := eval_binary_polynomial P 1 (freeHomogeneous_support hP) v
  simp only [ProjectiveGrid.binaryEval, Fin.sum_univ_succ] at he
  have h := he s
  have h0 := he (1,0)
  have h1 := he (0,1)
  simp only [freeEval]
  simp_all
  <;> ring

 theorem free_matrix_linear {ι κ : Type*}
    (A : Matrix ι κ (MvPolynomial Bool ℂ)) (hA : ∀ i j, FreeHomogeneous (A i j) 1)
    (s : ℂ × ℂ) :
    A.map (freeEval s) = s.1 • A.map (freeEval (1,0)) + s.2 • A.map (freeEval (0,1)) := by
  ext i j
  exact free_eval_linear (A i j) (hA i j) s

 theorem measured_source_linear (n : ℕ) (U : QMatrix (n+1))
    (k : Fin n) (fixed : Fin n → ℂ × ℂ) (E : Fin n → UnaryEffect)
    (s : ℂ × ℂ) :
    measureClosedToUnary n ((unitaryFreeSource U k fixed).map (freeEval s)) E =
      s.1 • measureClosedToUnary n ((unitaryFreeSource U k fixed).map (freeEval (1,0))) E +
      s.2 • measureClosedToUnary n ((unitaryFreeSource U k fixed).map (freeEval (0,1))) E := by
  rw [free_matrix_linear _ (unitaryFreeSource_homogeneous U k fixed) s]
  rw [← CoherentControlRecovery.productOutputContraction_eq_measure,
      ← CoherentControlRecovery.productOutputContraction_eq_measure,
      ← CoherentControlRecovery.productOutputContraction_eq_measure]
  ext y x
  simp only [CoherentControlRecovery.productOutputContraction_sum,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

end AmplitudeNorm.CoherentReversiblePencilRecovery
