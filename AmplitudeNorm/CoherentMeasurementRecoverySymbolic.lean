import AmplitudeNorm.CoherentMeasurementRecoveryMinor
import AmplitudeNorm.CoherentMeasurementRecoverySequential

/-! Literal product-output contraction over a coefficient ring. In particular,
the coefficient ring can be MvPolynomial in every input/output boundary,
including a distinguished free input. The last live output is never measured.
The matrix factorization and extraction of a nonzero child minor are proved,
not supplied by a certificate premise. -/
set_option maxHeartbeats 1000000
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery

variable {R : Type*} [CommRing R]

/-- Literal contraction of the first output against a two-coordinate effect. -/
def pinRows {n : ℕ} {ι : Type*} (A : Matrix (Bits (n+1)) ι R)
    (e : Bool → R) : Matrix (Bits n) ι R :=
  fun y x => e false * A (Fin.cons false y) x + e true * A (Fin.cons true y) x

/-- Contract the first n outputs, preserving the last output. -/
def productOutputContraction {ι : Type*} : (n : ℕ) →
    Matrix (Bits (n+1)) ι R → (Fin n → Bool → R) → Matrix (Bits 1) ι R
  | 0, A, _ => A
  | n+1, A, E => productOutputContraction n (pinRows A (E 0)) (fun i => E i.succ)

/-- A literal boundary contraction commutes with composition on the inputs. -/
theorem pinRows_mul {n : ℕ} {ι κ : Type*} [Fintype ι]
    (A : Matrix (Bits (n+1)) ι R) (B : Matrix ι κ R) (e : Bool → R) :
    pinRows (A * B) e = pinRows A e * B := by
  ext y x
  simp only [pinRows, Matrix.mul_apply, Finset.mul_sum, add_mul,
    Finset.sum_add_distrib, mul_assoc]

/-- Product-boundary contractions commute with right matrix composition. -/
theorem productOutputContraction_mul {ι κ : Type*} [Fintype ι] (n : ℕ)
    (A : Matrix (Bits (n+1)) ι R) (B : Matrix ι κ R) (E : Fin n → Bool → R) :
    productOutputContraction n (A * B) E = productOutputContraction n A E * B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [productOutputContraction, pinRows_mul]
    exact ih _ _

/-- The explicit downstream contraction matrix is obtained by applying the
same product effects to the identity. This is a polynomial matrix identity. -/
theorem productOutputContraction_factor {ι : Type*} (n : ℕ)
    (A : Matrix (Bits (n+1)) ι R) (E : Fin n → Bool → R) :
    productOutputContraction n A E =
      productOutputContraction n (1 : Matrix (Bits (n+1)) (Bits (n+1)) R) E * A := by
  simpa only [Matrix.one_mul] using
    productOutputContraction_mul n (1 : Matrix (Bits (n+1)) (Bits (n+1)) R) A E

/-- Every literal one-step child admits the required downstream factorization.
No effects or free input coordinates have been specialized. -/
theorem productOutputContraction_step_factor (n : ℕ)
    (A : Matrix (Bits (n+2)) (Bits 1) R) (E : Fin (n+1) → Bool → R) :
    productOutputContraction (n+1) A E =
      productOutputContraction n (1 : Matrix (Bits (n+1)) (Bits (n+1)) R)
        (fun i => E i.succ) * pinRows A (E 0) :=
  productOutputContraction_factor n _ _

/-- A nonzero total witness times final determinant directly produces a
nonzero child row-minor polynomial, with all remaining variables retained. -/
theorem child_minor_ne_zero_of_total_witness (n : ℕ)
    (A : Matrix (Bits (n+2)) (Bits 1) R) (E : Fin (n+1) → Bool → R)
    (P : R) (h : P * (productOutputContraction (n+1) A E).det ≠ 0) :
    ∃ rows : Bits 1 → Bits (n+1), ((pinRows A (E 0)).submatrix rows id).det ≠ 0 := by
  have hd := right_ne_zero_of_mul h
  rw [productOutputContraction_step_factor] at hd
  exact exists_nonzero_unary_minor_of_det_contraction _ _ hd

/-- Direct specialization to independent symbolic boundary coordinates. `σ`
may also contain the free input variables; none are evaluated here. -/
theorem symbolic_child_minor_ne_zero {σ K : Type*} [Field K] (n : ℕ)
    (A : Matrix (Bits (n+2)) (Bits 1) (MvPolynomial σ K))
    (port : Fin (n+1) → Bool → σ) (P : MvPolynomial σ K)
    (h : P * (productOutputContraction (n+1) A
      (fun i b => MvPolynomial.X (port i b))).det ≠ 0) :
    ∃ rows : Bits 1 → Bits (n+1),
      ((pinRows A (fun b => MvPolynomial.X (port 0 b))).submatrix rows id).det ≠ 0 :=
  child_minor_ne_zero_of_total_witness (R := MvPolynomial σ K) n A
    (fun i b => MvPolynomial.X (port i b)) P h

/-- Evaluation of one symbolic contraction agrees with the original physical
`measureMatrix`; bra coordinates are used literally, without conjugating them. -/
theorem pinRows_complex_eq_measureMatrix {n : ℕ}
    (A : Matrix (Bits (n+1)) (Bits 1) ℂ) (e : CoherentControl.UnaryEffect) :
    pinRows A (fun b => e Fin.elim0 (fun _ => b)) = CoherentControl.measureMatrix A e := by
  ext y x
  rw [CoherentControl.measureMatrix_apply]
  rfl

end AmplitudeNorm.CoherentMeasurementRecovery
