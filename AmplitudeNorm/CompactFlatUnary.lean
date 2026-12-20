import AmplitudeNorm.CompactUnaryMarginal
import AmplitudeNorm.CompactFlatProbability

/-! Actual computational-ray unary marginals are deterministic or fair. All
positive matrices used here are already realized by directed gadgets. -/
noncomputable section
namespace AmplitudeNorm.CompactFlatUnary
open CompactUnary CircuitTensor
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem positive_column_zero (M : Matrix ι ι ℂ) (hp : M.PosSemidef) (x : ι)
    (hx : M x x=0) : ∀ y, M y x=0 := by
  have h : star (Pi.single x (1 : ℂ)) ⬝ᵥ M.mulVec (Pi.single x 1) = 0 := by
    simpa using hx
  have hc := hp.dotProduct_mulVec_zero_iff.mp h
  intro y
  simpa using congrFun hc y

/-- Sparse columns plus positivity force an actually available positive unary
to be diagonal. Positivity is essential: a flip itself is not positive. -/
theorem positive_unary_diagonal {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (T : Gadget (DaggerLibrary.library G) 1 1) (hp : T.matrix.PosSemidef) :
    T.matrix = Matrix.diagonal (fun x => T.matrix x x) := by
  have h0 := T.unary_column_zero (DaggerLibrary.no_coherence hcoh) (fun _ => false)
  have h1 := T.unary_column_zero (DaggerLibrary.no_coherence hcoh) (fun _ => true)
  have h10 : T.matrix (fun _ => true) (fun _ => false)=0 := by
    rcases h0 with hz | hz
    · exact positive_column_zero T.matrix hp _ hz _
    · exact hz
  have h01 : T.matrix (fun _ => false) (fun _ => true)=0 := by
    rcases h1 with hz | hz
    · exact hz
    · exact positive_column_zero T.matrix hp _ hz _
  ext y x
  have hy : y=fun _ => y 0 := (unaryBits.apply_symm_apply y).symm
  have hx : x=fun _ => x 0 := (unaryBits.apply_symm_apply x).symm
  rw [hy,hx]
  cases y 0 <;> cases x 0 <;> simp [Matrix.diagonal_apply,h10,h01,funext_iff]

/-- The no-filter hypothesis excludes unequal nonzero diagonal entries. -/
theorem positive_unary_balanced {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (T : Gadget (DaggerLibrary.library G) 1 1)
    (hp : T.matrix.PosSemidef) :
    T.matrix (fun _ => false) (fun _ => false)=0 ∨
    T.matrix (fun _ => true) (fun _ => true)=0 ∨
    T.matrix (fun _ => false) (fun _ => false)=T.matrix (fun _ => true) (fun _ => true) := by
  by_cases h0 : T.matrix (fun _ => false) (fun _ => false)=0
  · exact Or.inl h0
  by_cases h1 : T.matrix (fun _ => true) (fun _ => true)=0
  · exact Or.inr (Or.inl h1)
  apply Or.inr ∘ Or.inr
  have he := positive_unary_diagonal hcoh T hp
  have hd : T.matrix.det ≠ 0 := by
    rw [unary_det]
    have h01 : T.matrix (fun _ => false) (fun _ => true)=0 := by
      have h := congrArg (fun M : QMatrix 1 => M (fun _ => false) (fun _ => true)) he
      simpa [Matrix.diagonal_apply,funext_iff] using h
    have h10 : T.matrix (fun _ => true) (fun _ => false)=0 := by
      have h := congrArg (fun M : QMatrix 1 => M (fun _ => true) (fun _ => false)) he
      simpa [Matrix.diagonal_apply,funext_iff] using h
    simp only [h01,h10,mul_zero,sub_zero]
    exact mul_ne_zero h0 h1
  obtain ⟨c,hc,hTc⟩ := dagger_positive_scalar hf T hp hd
  simp [hTc]

def lastMass {n : ℕ} (s : Bits (n+1) → ℂ) (b : Bool) : ℝ :=
  ∑ z : Bits n, Complex.normSq (s (join z (fun _ => b)))

theorem marginal_diagonal {n : ℕ} (s : Bits (n+1) → ℂ) (b : Bool) :
    marginalMatrix s (fun _ => b) (fun _ => b) = (lastMass s b : ℂ) := by
  simp only [marginalMatrix,lastMass,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Complex.normSq_eq_conj_mul_self]
  simp [Complex.star_def,mul_comm]

/-- Includes every computationally postselected state, since S is an arbitrary
actual state gadget. The zero state is permitted and gives both masses zero. -/
theorem state_last_balanced {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) {n : ℕ} (S : Gadget (DaggerLibrary.library G) 0 (n+1)) :
    lastMass (fun y => S.matrix y Fin.elim0) false=0 ∨
    lastMass (fun y => S.matrix y Fin.elim0) true=0 ∨
    lastMass (fun y => S.matrix y Fin.elim0) false=lastMass (fun y => S.matrix y Fin.elim0) true := by
  have hp : (marginalGadget S).matrix.PosSemidef := by
    rw [marginalGadget_matrix]
    exact marginalMatrix_positive _
  have h := positive_unary_balanced hcoh hf (marginalGadget S) hp
  simpa only [marginalGadget_matrix,marginal_diagonal,Complex.ofReal_eq_zero,Complex.ofReal_inj] using h

end AmplitudeNorm.CompactFlatUnary
