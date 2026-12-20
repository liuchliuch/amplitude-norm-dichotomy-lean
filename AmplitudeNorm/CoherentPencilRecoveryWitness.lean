import AmplitudeNorm.CoherentPencilRecoveryPorts
import AmplitudeNorm.CompactUnaryTernaryWitness

/-! Literal homogeneous independence minors of a three-port coefficient tensor.
The free input is never numerically specialized in the resulting witness. -/
noncomputable section
namespace AmplitudeNorm.CoherentPencilRecovery
open MvPolynomial CompactUnary StateTensorPolynomial TensorFactorMinor
variable {τ K : Type*} [Fintype τ] [DecidableEq τ] [Field K]

/-- Two rows of the four-by-two vectorized coefficient pencil. The first
tensor index is the free input; the other two are matrix input/output indices. -/
def independenceMinor (v : Bool → Bool → Bool → (τ → Bool) → K)
    (z w : Bool × Bool) : MvPolynomial (τ × Bool) K :=
  boundaryPolynomial (v false z.1 z.2)*boundaryPolynomial (v true w.1 w.2)-
    boundaryPolynomial (v true z.1 z.2)*boundaryPolynomial (v false w.1 w.2)

theorem independenceMinor_multihomogeneous (v : Bool → Bool → Bool → (τ → Bool) → K)
    (z w : Bool × Bool) : ∀ a ∈ (independenceMinor v z w).support, ∀ i,
      a (i,false)+a (i,true)=2 := by
  intro a ha i
  have h : IsWeightedHomogeneous (pairWeight i) (independenceMinor v z w) 2 :=
    ((boundaryPolynomial_weighted (v false z.1 z.2) i).mul
      (boundaryPolynomial_weighted (v true w.1 w.2) i)).sub
    ((boundaryPolynomial_weighted (v true z.1 z.2) i).mul
      (boundaryPolynomial_weighted (v false w.1 w.2) i))
  simpa only [pairWeight_apply] using h (mem_support_iff.mp ha)

theorem firstThirdMinor_expansion (v : Bool → Bool → Bool → K) (d : K × K) :
    firstThirdMinor v d =
      d.1^2*(v false false false*v true false true-v true false false*v false false true)+
      d.1*d.2*(v false false false*v true true true-v true false false*v false true true)+
      d.1*d.2*(v false true false*v true false true-v true true false*v false false true)+
      d.2^2*(v false true false*v true true true-v true true false*v false true true) := by
  unfold firstThirdMinor
  ring

/-- Connectivity of the free input with the retained output forces at least
one nonzero literal independence minor over the remaining polynomial ring. -/
theorem exists_independenceMinor [Infinite K]
    (v : Bool → Bool → Bool → (τ → Bool) → K)
    (hfirst : symbolicDet (tensorPolynomial (ternaryFirstThird v)) ≠ 0) :
    ∃ z w : Bool × Bool, independenceMinor v z w ≠ 0 := by
  obtain ⟨d,hd⟩ := exists_extraSlice_nonzero (ternaryFirstThird v) hfirst
  by_contra hn
  push Not at hn
  apply hd
  apply MvPolynomial.funext
  intro t
  let p : τ → K × K := fun i => (t (i,false),t (i,true))
  have ht : (fun x : τ × Bool => if x.2 then (p x.1).2 else (p x.1).1)=t := by
    funext x
    cases x with
    | mk i b => cases b <;> rfl
  rw [← ht,eval_boundaryDet,firstThirdMinor_eq,firstThirdMinor_expansion]
  have he (z w : Bool × Bool) :
      (ternaryContractCoefficients v p) false z.1 z.2*(ternaryContractCoefficients v p) true w.1 w.2-
      (ternaryContractCoefficients v p) true z.1 z.2*(ternaryContractCoefficients v p) false w.1 w.2=0 := by
    have hh := congrArg (eval (fun x : τ × Bool => if x.2 then (p x.1).2 else (p x.1).1)) (hn z w)
    simpa only [independenceMinor,map_sub,map_mul,map_zero,eval_boundaryPolynomial,
      ternaryContractCoefficients] using hh
  rw [he (false,false) (false,true),he (false,false) (true,true),
    he (true,false) (false,true),he (true,false) (true,true)]
  simp

/-- Two connected retained pair minors supply simultaneously the nonsingular
pencil determinant and an independent-column minor, with exact degree two. -/
theorem symbolic_pencil_witness [Infinite K]
    (v : Bool → Bool → Bool → (τ → Bool) → K)
    (hfirst : symbolicDet (tensorPolynomial (ternaryFirstThird v)) ≠ 0)
    (hsecond : symbolicDet (tensorPolynomial (ternarySecondThird v)) ≠ 0) :
    ∃ z w : Bool × Bool, independenceMinor v z w ≠ 0 ∧
      (∀ a ∈ (independenceMinor v z w).support, ∀ i, a (i,false)+a (i,true)=2) ∧
      boundaryDet (tensorSlices (ternarySecondThird v)) ≠ 0 ∧
      (∀ a ∈ (boundaryDet (tensorSlices (ternarySecondThird v))).support, ∀ i,
        a (i,false)+a (i,true)=2) := by
  obtain ⟨z,w,hw⟩ := exists_independenceMinor v hfirst
  exact ⟨z,w,hw,independenceMinor_multihomogeneous v z w,
    boundaryDet_ne_zero_of_symbolicDet _ hsecond,boundaryDet_multihomogeneous _⟩

end AmplitudeNorm.CoherentPencilRecovery
