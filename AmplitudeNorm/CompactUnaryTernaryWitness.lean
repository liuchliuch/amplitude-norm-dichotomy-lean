import AmplitudeNorm.CompactUnaryTernaryGrid

/-! Specialize one spectator coordinate of each of two nonzero symbolic
minors, then choose a common five-ray grid on all truly pinned boundaries. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open MvPolynomial StateTensorPolynomial TensorFactorMinor
variable {τ K : Type*} [Fintype τ] [DecidableEq τ] [Field K]

/-- Contract one extra binary index in arbitrary homogeneous coordinates. -/
def extraSlice (A : Bool → Bool → (Unit ⊕ τ → Bool) → K) (d : K × K) :
    Bool → Bool → (τ → Bool) → K := fun a b z =>
  A a b (Sum.elim (fun _ => false) z) * d.1 + A a b (Sum.elim (fun _ => true) z) * d.2

theorem boundaryContract_extra (v : (Unit ⊕ τ → Bool) → K)
    (d : K × K) (p : τ → K × K) :
    boundaryContract v (Sum.elim (fun _ => d) p) =
      boundaryContract (fun z => v (Sum.elim (fun _ => false) z) * d.1 +
        v (Sum.elim (fun _ => true) z) * d.2) p := by
  classical
  rw [boundaryContract,
    ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow Unit τ Bool).symm]
  simp only [Fintype.sum_prod_type, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique]
  rw [← Equiv.sum_comp (Equiv.funUnique Unit Bool).symm]
  have hu (b : Bool) : (Equiv.funUnique Unit Bool).symm b = fun _ => b := by
    funext u
    cases u
    rfl
  simp only [hu, Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
  simp only [boundaryContract, Finset.sum_add_distrib, add_mul, mul_assoc]
  rw [add_comm]
  rfl

theorem contractDet_extra (A : Bool → Bool → (Unit ⊕ τ → Bool) → K)
    (d : K × K) (p : τ → K × K) :
    contractDet A (Sum.elim (fun _ => d) p) = contractDet (extraSlice A d) p := by
  unfold contractDet extraSlice
  simp only [boundaryContract_extra]

/-- A nonzero full symbolic minor has a nonzero minor after mathematically
fixing its spectator coordinate. This fixes no physical boundary. -/
theorem exists_extraSlice_nonzero [Infinite K]
    (v : (Bool ⊕ (Unit ⊕ τ) → Bool) → K)
    (h : symbolicDet (tensorPolynomial v) ≠ 0) :
    ∃ d : K × K, boundaryDet (extraSlice (tensorSlices v) d) ≠ 0 := by
  have hex : ∃ t : Unit ⊕ τ → K, eval t (symbolicDet (tensorPolynomial v)) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h (MvPolynomial.funext (fun t => by simpa using hn t))
  obtain ⟨t,ht⟩ := hex
  refine ⟨(1,t (.inl ())), ?_⟩
  apply boundaryDet_ne_zero_of_affine _ (fun i => t (.inr i))
  rw [eval_symbolicDet_tensor] at ht
  have he : (fun i => ((1 : K),t i)) =
      Sum.elim (fun _ : Unit => (1,t (.inl ()))) (fun i : τ => (1,t (.inr i))) := by
    funext i
    cases i with
    | inl u => cases u; rfl
    | inr i => rfl
  have ht' : contractDet (tensorSlices v)
      (Sum.elim (fun _ : Unit => (1,t (.inl ()))) (fun i : τ => (1,t (.inr i)))) ≠ 0 := by
    convert ht using 1
    congr 1
    exact he.symm
  simpa only [contractDet_extra] using ht'

/-- First and third retained coordinates as a symbolic matrix; the second
coordinate is a spectator, not a pinned physical wire. -/
def ternaryFirstThird (v : Bool → Bool → Bool → (τ → Bool) → K) :
    (Bool ⊕ (Unit ⊕ τ) → Bool) → K := fun s =>
  v (s (.inl false)) (s (.inr (.inl ()))) (s (.inl true)) (fun i => s (.inr (.inr i)))

/-- Second and third retained coordinates as a symbolic matrix. -/
def ternarySecondThird (v : Bool → Bool → Bool → (τ → Bool) → K) :
    (Bool ⊕ (Unit ⊕ τ) → Bool) → K := fun s =>
  v (s (.inr (.inl ()))) (s (.inl false)) (s (.inl true)) (fun i => s (.inr (.inr i)))

def ternaryContractCoefficients (v : Bool → Bool → Bool → (τ → Bool) → K)
    (p : τ → K × K) : Bool → Bool → Bool → K := fun a b c => boundaryContract (v a b c) p

def firstThirdMinor (w : Bool → Bool → Bool → K) (d : K × K) : K :=
  (w false false false * d.1 + w false true false * d.2) *
    (w true false true * d.1 + w true true true * d.2) -
  (w false false true * d.1 + w false true true * d.2) *
    (w true false false * d.1 + w true true false * d.2)

def secondThirdMinor (w : Bool → Bool → Bool → K) (d : K × K) : K :=
  (w false false false * d.1 + w true false false * d.2) *
    (w false true true * d.1 + w true true true * d.2) -
  (w false false true * d.1 + w true false true * d.2) *
    (w false true false * d.1 + w true true false * d.2)

theorem boundaryContract_add_mul (v w : (τ → Bool) → K) (a b : K) (p : τ → K × K) :
    boundaryContract (fun z => v z * a + w z * b) p =
      boundaryContract v p * a + boundaryContract w p * b := by
  simp only [boundaryContract, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro z hz <;> ring

theorem firstThirdMinor_eq (v : Bool → Bool → Bool → (τ → Bool) → K)
    (p : τ → K × K) (d : K × K) :
    contractDet (extraSlice (tensorSlices (ternaryFirstThird v)) d) p =
      firstThirdMinor (ternaryContractCoefficients v p) d := by
  unfold contractDet extraSlice tensorSlices ternaryFirstThird retainedBits
  simp only [
    Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true,
    boundaryContract_add_mul, firstThirdMinor, ternaryContractCoefficients]

theorem secondThirdMinor_eq (v : Bool → Bool → Bool → (τ → Bool) → K)
    (p : τ → K × K) (d : K × K) :
    contractDet (extraSlice (tensorSlices (ternarySecondThird v)) d) p =
      secondThirdMinor (ternaryContractCoefficients v p) d := by
  unfold contractDet extraSlice tensorSlices ternarySecondThird retainedBits
  simp only [
    Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true,
    boundaryContract_add_mul, secondThirdMinor, ternaryContractCoefficients]

/-- Two connected symbolic minors remain nonzero after one common literal
choice from five available rays at each pinned boundary. The two witness
vectors are algebraic tests on the retained outputs, not gadget operations. -/
theorem exists_ternary_indexed_witness [Infinite K] {q : ℕ} (hq : 5 ≤ q)
    (v : Bool → Bool → Bool → (τ → Bool) → K)
    (hfirst : symbolicDet (tensorPolynomial (ternaryFirstThird v)) ≠ 0)
    (hsecond : symbolicDet (tensorPolynomial (ternarySecondThird v)) ≠ 0)
    (F : τ → Fin q → K × K)
    (hn : ∀ i j, ProjectiveGrid.NonzeroRay (F i j))
    (hd : ∀ i, Pairwise (fun j k => ProjectiveGrid.DistinctRays (F i j) (F i k))) :
    ∃ j : τ → Fin q, ∃ d e : K × K,
      firstThirdMinor (ternaryContractCoefficients v (fun i => F i (j i))) d ≠ 0 ∧
      secondThirdMinor (ternaryContractCoefficients v (fun i => F i (j i))) e ≠ 0 := by
  obtain ⟨d,hd'⟩ := exists_extraSlice_nonzero (ternaryFirstThird v) hfirst
  obtain ⟨e,he'⟩ := exists_extraSlice_nonzero (ternarySecondThird v) hsecond
  obtain ⟨j,hj,hj'⟩ := exists_two_nonzero_indexed_grid hq
    (extraSlice (tensorSlices (ternaryFirstThird v)) d)
    (extraSlice (tensorSlices (ternarySecondThird v)) e) hd' he' F hn hd
  exact ⟨j,d,e, by simpa only [firstThirdMinor_eq] using hj,
    by simpa only [secondThirdMinor_eq] using hj'⟩

end AmplitudeNorm.CompactUnary
