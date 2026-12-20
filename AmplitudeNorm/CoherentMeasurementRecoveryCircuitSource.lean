import AmplitudeNorm.CoherentMeasurementRecoveryCircuitInputs
import AmplitudeNorm.CoherentMeasurementRecoveryCircuitDegrees

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial CoherentControl ProjectiveGrid CircuitTensor
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

def pairState (v : ℂ × ℂ) : UnaryState := fun x _ => if x 0 then v.2 else v.1

def freeProductVector {n : ℕ} (k : Fin n) (fixed : Fin n → ℂ × ℂ)
    (x : Bits n) : MvPolynomial Bool ℂ :=
  ∏ i, if i=k then X (x i) else C (if x i then (fixed i).2 else (fixed i).1)

/-- Polynomial matrix of the actual circuit with one retained input, one
free product input, and all other input ancillas fixed. -/
def circuitFreeSource {G : Library} {n : ℕ} (C : Circuit G (n+1))
    (k : Fin n) (fixed : Fin n → ℂ × ℂ) :
    Matrix (Bits (n+1)) (Bits 1) (MvPolynomial Bool ℂ) :=
  C.eval.map MvPolynomial.C * inputFromVector (freeProductVector k fixed)

theorem freeProductVector_homogeneous {n : ℕ} (k : Fin n) (fixed : Fin n → ℂ × ℂ)
    (x : Bits n) : FreeHomogeneous (freeProductVector k fixed x) 1 := by
  classical
  have h := IsWeightedHomogeneous.prod (w := fun _ : Bool => (1 : ℕ)) Finset.univ
    (fun i => if i=k then (X (x i) : MvPolynomial Bool ℂ) else C (if x i then (fixed i).2 else (fixed i).1))
    (fun i => if i=k then 1 else 0) (fun i _ => by
      by_cases hi : i=k
      · simp only [hi, ite_true]
        exact isWeightedHomogeneous_X ℂ (fun _ => 1) (x k)
      · simp only [hi, ite_false]
        exact isWeightedHomogeneous_C (fun _ => 1) _)
  simpa [freeProductVector, FreeHomogeneous] using h

theorem circuitFreeSource_homogeneous {G : Library} {n : ℕ} (C : Circuit G (n+1))
    (k : Fin n) (fixed : Fin n → ℂ × ℂ) :
    ∀ i j, FreeHomogeneous (circuitFreeSource C k fixed i j) 1 := by
  classical
  intro i j
  apply IsWeightedHomogeneous.sum
  intro z hz
  change IsWeightedHomogeneous _ (MvPolynomial.C (C.eval i z) *
    (freeProductVector k fixed (z ∘ left n 1) *
      (1 : Matrix (Bits 1) (Bits 1) (MvPolynomial Bool ℂ)) (z ∘ right n 1) j)) 1
  by_cases he : z ∘ right n 1 = j
  · simpa [Matrix.one_apply, he] using (freeProductVector_homogeneous k fixed _).C_mul (C.eval i z)
  · simp only [Matrix.one_apply, he, ite_false, mul_zero]
    exact isWeightedHomogeneous_zero ℂ _ _

theorem freeProductVector_eval {n : ℕ} (k : Fin n) (fixed : Fin n → ℂ × ℂ)
    (s : ℂ × ℂ) (x : Bits n) :
    freeEval s (freeProductVector k fixed x) =
      boundaryProductState (fun i => pairState (if i=k then s else fixed i)) x Fin.elim0 := by
  classical
  simp only [freeProductVector, map_prod, boundaryProductState]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hik : i=k <;> simp [hik, pairState, freeEval]

theorem product_pairs_ne_zero {n : ℕ} (v : Fin n → ℂ × ℂ)
    (hv : ∀ i, NonzeroRay (v i)) :
    (fun x => boundaryProductState (fun i => pairState (v i)) x Fin.elim0) ≠ 0 := by
  classical
  have he : ∀ i, ∃ b : Bool, (if b then (v i).2 else (v i).1) ≠ 0 := by
    intro i
    rcases hv i with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  choose b hb using he
  intro hz
  have h := congrFun hz b
  apply Finset.prod_ne_zero_iff.mpr (fun i _ => hb i)
  exact h

theorem circuitFreeSource_eval {G : Library} {n : ℕ} (C : Circuit G (n+1))
    (k : Fin n) (fixed : Fin n → ℂ × ℂ) (s : ℂ × ℂ) :
    (circuitFreeSource C k fixed).map (freeEval s) =
      C.eval * inputFromVector
        (fun x => boundaryProductState (fun i => pairState (if i=k then s else fixed i)) x Fin.elim0) := by
  classical
  funext i j
  simp only [circuitFreeSource, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, inputFromVector]
  apply Finset.sum_congr rfl
  intro z hz
  rw [freeProductVector_eval]
  simp [Matrix.one_apply, freeEval]

theorem circuitFreeSource_available {G : Library} {n : ℕ} (C : Circuit G (n+1))
    (k : Fin n) (fixed : Fin n → ℂ × ℂ)
    (hf : ∀ i, i ≠ k → pairState (fixed i) ∈ rectangularClosure G 0 1)
    (s : ℂ × ℂ) (hs : pairState s ∈ rectangularClosure G 0 1) :
    (circuitFreeSource C k fixed).map (freeEval s) ∈ rectangularClosure G 1 (n+1) := by
  classical
  rw [circuitFreeSource_eval]
  apply rectangular_mul (circuit_available C)
  apply inputFromVector_available
  change boundaryProductState (fun i => pairState (if i=k then s else fixed i)) ∈ rectangularClosure G 0 n
  apply boundaryProductState_available
  intro i
  by_cases hi : i=k
  · simpa [hi] using hs
  · simpa [hi] using hf i hi

theorem circuitFreeSource_isometry {G : Library} {n : ℕ} (C : Circuit G (n+1))
    (k : Fin n) (fixed : Fin n → ℂ × ℂ)
    (hf : ∀ i, i ≠ k → NonzeroRay (fixed i)) (s : ℂ × ℂ) (hs : NonzeroRay s) :
    ∃ c : ℝ, 0 < c ∧
      ((circuitFreeSource C k fixed).map (freeEval s)).conjTranspose *
        (circuitFreeSource C k fixed).map (freeEval s) = (c : ℂ) • 1 := by
  classical
  rw [circuitFreeSource_eval]
  apply circuit_product_scaled_isometry
  apply product_pairs_ne_zero
  intro i
  by_cases hi : i=k
  · simpa [hi] using hs
  · simpa [hi] using hf i hi

end AmplitudeNorm.CoherentMeasurementRecovery
