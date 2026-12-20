import AmplitudeNorm.CoherentMeasurementRecoveryAutomaticSelection
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial ProjectiveGrid

/-- Homogeneity in the untouched free input pair. -/
def FreeHomogeneous (P : MvPolynomial Bool ℂ) (d : ℕ) : Prop :=
  IsWeightedHomogeneous (fun _ : Bool => (1 : ℕ)) P d

theorem freeWeight (a : Bool →₀ ℕ) :
    Finsupp.weight (fun _ : Bool => (1 : ℕ)) a = a false + a true := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_bool]
  simp [add_comm]

theorem freeHomogeneous_support {P : MvPolynomial Bool ℂ} {d : ℕ}
    (h : FreeHomogeneous P d) : ∀ a ∈ P.support, a false + a true = d := by
  intro a ha
  simpa only [freeWeight] using h (mem_support_iff.mp ha)

theorem eval_binary_polynomial (P : MvPolynomial Bool ℂ) (d : ℕ)
    (hh : ∀ a ∈ P.support, a false + a true = d) (v : ℂ × ℂ) :
    eval (fun b => if b then v.2 else v.1) P =
      binaryEval d (fun k => P.coeff (binaryExponent d k)) v := by
  conv_lhs => rw [binary_polynomial_reconstruction d P hh]
  simp only [eval_sum, eval_monomial, binaryEval]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finsupp.prod_fintype _ _ (by simp), Fintype.prod_bool]
  simp only [binaryExponent_true, binaryExponent_false, Bool.false_eq_true, ite_true, ite_false]
  ring

theorem finite_free_polynomial_zeros (S : Set (ℂ × ℂ))
    (hnz : ∀ v ∈ S, NonzeroRay v)
    (hdist : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → DistinctRays v w)
    (P : MvPolynomial Bool ℂ) (d : ℕ)
    (hh : ∀ a ∈ P.support, a false + a true = d) (hP : P ≠ 0) :
    {v ∈ S | eval (fun b => if b then v.2 else v.1) P = 0}.Finite := by
  have hc : (fun k => P.coeff (binaryExponent d k)) ≠ 0 := by
    intro h
    apply hP
    rw [binary_polynomial_reconstruction d P hh]
    apply Finset.sum_eq_zero
    intro k hk
    rw [congrFun h k]
    simp
  simpa only [eval_binary_polynomial P d hh] using finite_binary_zeros S hnz hdist d _ hc

/-- A square unary determinant has twice the common entry degree. -/
theorem freeHomogeneous_det (A : Matrix (Bits 1) (Bits 1) (MvPolynomial Bool ℂ))
    (d : ℕ) (hA : ∀ i j, FreeHomogeneous (A i j) d) : FreeHomogeneous A.det (d+d) := by
  rw [← Matrix.det_submatrix_equiv_self CompactUnary.unaryFin, Matrix.det_fin_two]
  exact ((hA _ _).mul (hA _ _)).sub ((hA _ _).mul (hA _ _))

theorem freeHomogeneous_pin {n : ℕ}
    (A : Matrix (Bits (n+1)) (Bits 1) (MvPolynomial Bool ℂ))
    (d : ℕ) (hA : ∀ i j, FreeHomogeneous (A i j) d) (v : ℂ × ℂ) :
    ∀ i j, FreeHomogeneous (pinRows A (fun b => C (if b then v.2 else v.1)) i j) d := by
  intro i j
  exact ((hA _ _).C_mul v.1).add ((hA _ _).C_mul v.2)

/-- Original free-pair homogeneity survives ALL output choices. -/
theorem specializeBoundaries_preserves_free_degree (n : ℕ)
    (P : MvPolynomial (BoundaryVariables Bool n) ℂ) (d : Fin n → ℕ)
    (hh : BoundaryHomogeneous n P d) (D : ℕ)
    (hfree : ∀ a ∈ P.support, a (baseVariable n false) + a (baseVariable n true) = D)
    (E : Fin n → ℂ × ℂ) :
    ∀ a ∈ (specializeBoundaries n P E).support, a false + a true = D := by
  induction n with
  | zero => exact hfree
  | succ n ih =>
    apply ih (specializePair P (E 0)) (fun i => d i.succ) (hh.specialize (E 0))
    intro a ha
    exact specializePair_preserves_pair_degree P (d 0)
      (fun a ha => by simpa [boundaryVariable, BoundaryVariables, Fin.cases_zero] using hh a ha 0)
      (baseVariable n false) (baseVariable n true) D hfree (E 0) a ha

end AmplitudeNorm.CoherentMeasurementRecovery
