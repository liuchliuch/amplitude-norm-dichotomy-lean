import AmplitudeNorm.CoherentControlResumeTensorLines
import AmplitudeNorm.CoherentControlTracefreeLines

/-! The infinite product-boundary grid fixes a single literal transition line.
The polynomial is built from the actual transported matrix-unit coefficients;
its linear extension is the directed ancillary transition family. -/
noncomputable section
namespace AmplitudeNorm.CoherentControl
open CompactUnary

/-- Two independent Boolean boundary strings as one tensor index. -/
def boundaryPairEquiv (n : ℕ) : (Bits n × Bits n) ≃ ((Bool × Fin n) → Bool) where
  toFun p := fun i => if i.1 then p.2 i.2 else p.1 i.2
  invFun b := (fun i => b (false, i), fun i => b (true, i))
  left_inv p := by simp
  right_inv b := by funext ⟨i, j⟩; cases i <;> rfl

/-- Independent ket and bra affine coordinates. The bra coordinates already
include conjugation; they are independent variables in the polynomial proof. -/
def affineBoundaryMatrix {n : ℕ} (x : Bool × Fin n → ℂ) : Matrix (Bits n) (Bits n) ℂ :=
  fun s t => affineTensor x (boundaryPairEquiv n (s,t))

/-- Literal coefficients of the directed transition family. -/
def transitionCoefficientTensor {n : ℕ} (U : BipartiteMatrix (Bits n))
    (b : (Bool × Fin n) → Bool) (e : Bool × Bool) : ℂ :=
  transportedUnit U e.2 e.1 (true, (boundaryPairEquiv n).symm b |>.2)
    (false, (boundaryPairEquiv n).symm b |>.1)

/-- Summing the actual coefficient tensor gives precisely the original
transition formula, with no physical sum or new primitive being postulated. -/
theorem transitionCoefficientTensor_sum {n : ℕ} (U : BipartiteMatrix (Bits n))
    (B : Matrix (Bits n) (Bits n) ℂ) (e : Bool × Bool) :
    (∑ b, B ((boundaryPairEquiv n).symm b).1 ((boundaryPairEquiv n).symm b).2 *
      transitionCoefficientTensor U b e) = transitionFamily U B e.1 e.2 := by
  rw [← (boundaryPairEquiv n).sum_comp]
  simp only [Equiv.symm_apply_apply, transitionCoefficientTensor, Fintype.sum_prod_type]
  rfl

theorem transitionCoefficientTensor_affine_sum {n : ℕ} (U : BipartiteMatrix (Bits n))
    (x : Bool × Fin n → ℂ) (e : Bool × Bool) :
    (∑ b, transitionCoefficientTensor U b e * affineTensor x b) =
      transitionFamily U (affineBoundaryMatrix x) e.1 e.2 := by
  have h := transitionCoefficientTensor_sum U (affineBoundaryMatrix x) e
  simpa only [affineBoundaryMatrix, Prod.mk.eta, Equiv.apply_symm_apply, mul_comm] using h

/-- An actual transition family cannot switch lines on an infinite independent
boundary grid. In particular the resulting line contains every ancillary
operator, including operators not asserted physically available. -/
theorem transitionFamily_fixed_line_of_grid {n : ℕ} {ι : Type*} [Fintype ι]
    (U : BipartiteMatrix (Bits n)) (L : ι → Matrix Bool Bool ℂ)
    (hL : ∀ j, L j ≠ 0) (S : (Bool × Fin n) → Set ℂ) (hS : ∀ i, (S i).Infinite)
    (hcover : ∀ x : (Bool × Fin n) → ℂ, (∀ i, x i ∈ S i) →
      ∃ j : ι, ∃ c : ℂ, transitionFamily U (affineBoundaryMatrix x) = c • L j) :
    ∃ j : ι, ∀ B : Matrix (Bits n) (Bits n) ℂ,
      ∃ c : ℂ, transitionFamily U B = c • L j := by
  have hn (j : ι) : ∃ e : Bool × Bool, L j e.1 e.2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hL j
    ext a b
    exact h (a,b)
  obtain ⟨j, hj⟩ := tensor_linear_extension_in_one_line (transitionCoefficientTensor U)
    (fun j e => L j e.1 e.2) hn S hS (by
      intro x hx
      obtain ⟨j, c, hc⟩ := hcover x hx
      refine ⟨j, c, ?_⟩
      intro e
      rw [transitionCoefficientTensor_affine_sum, hc]
      rfl)
  refine ⟨j, ?_⟩
  intro B
  obtain ⟨c, hc⟩ := hj (fun b => B ((boundaryPairEquiv n).symm b).1 ((boundaryPairEquiv n).symm b).2)
  refine ⟨c, ?_⟩
  ext a b
  simpa only [transitionCoefficientTensor_sum, Matrix.smul_apply, smul_eq_mul] using hc (a,b)

/-- Reindexing unary matrices is mathematical notation, not a circuit. -/
def boolUnary (M : QMatrix 1) : Matrix Bool Bool ℂ := M.submatrix unaryBits unaryBits

@[simp] theorem boolUnary_smul (c : ℂ) (M : QMatrix 1) : boolUnary (c • M) = c • boolUnary M := rfl
@[simp] theorem boolUnary_zero : boolUnary (0 : QMatrix 1) = 0 := rfl
@[simp] theorem boolUnary_mul (M N : QMatrix 1) : boolUnary (M*N) = boolUnary M * boolUnary N := by
  exact (Matrix.submatrix_mul_equiv M N unaryBits unaryBits unaryBits).symm
@[simp] theorem boolUnary_one : boolUnary (1 : QMatrix 1) = 1 := by simp [boolUnary]
@[simp] theorem boolUnary_adjoint (M : QMatrix 1) : boolUnary M.conjTranspose = (boolUnary M).conjTranspose := rfl

theorem boolUnary_injective : Function.Injective boolUnary := by
  intro M N he
  ext y x
  obtain ⟨a, rfl⟩ := unaryBits.surjective y
  obtain ⟨b, rfl⟩ := unaryBits.surjective x
  exact congrArg (fun A : Matrix Bool Bool ℂ => A a b) he

/-- A scalar-unitary tracefree line is excluded by the already proved
Hermitian-line obstruction, independently of any physical coordinate frame. -/
theorem transitionFamily_scalarUnitary_line_zero {n : ℕ} (U : BipartiteMatrix (Bits n))
    (hU : U * U.conjTranspose = 1) (M : QMatrix 1)
    (hM : IsScalarUnitary M) (ht : M.trace = 0)
    (hline : ∀ B : Matrix (Bits n) (Bits n) ℂ,
      ∃ c : ℂ, transitionFamily U B = c • boolUnary M) :
    ∀ B : Matrix (Bits n) (Bits n) ℂ, transitionFamily U B = 0 := by
  obtain ⟨r, _, H, hh, _, he⟩ := tracefree_scalarUnitary_hermitian_line M hM ht
  apply transitionFamily_hermitian_line_implies_zero U hU (boolUnary H)
    (hh.submatrix unaryBits)
  intro B
  obtain ⟨c, hc⟩ := hline B
  refine ⟨c*r, ?_⟩
  rw [hc, he, boolUnary_smul, smul_smul]

end AmplitudeNorm.CoherentControl
