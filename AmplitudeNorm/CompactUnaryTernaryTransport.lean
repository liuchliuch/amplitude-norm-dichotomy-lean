import AmplitudeNorm.CompactUnaryTernaryGadget
import AmplitudeNorm.CompactUnaryTernaryWitness

/-! Exact transport between retained input/output Choi minors and the
homogeneous coefficient tensor of an actual ternary contraction. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open CircuitTensor CompactBoundary MvPolynomial StateTensorPolynomial TensorFactorMinor

/-- The three retained bits are the two ordered outputs and one input. -/
def ternaryTensor {G : Library} {m n p r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n)
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n) :
    Bool → Bool → Bool → ((Fin r ⊕ Fin p) → Bool) → ℂ := fun a b c z =>
  T.matrix (join (fun i => z (.inl i)) (retainedBits a b ∘ finTwoEquiv) ∘ outputOrder.symm)
    (join (fun i => z (.inr i)) (fun _ => c) ∘ inputOrder.symm)

/-- Exact homogeneous coefficients, including adjoint conjugation on outputs. -/
theorem ternaryContract_homogeneous {G : Library} {m n p r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n)
    (P : Fin p → Gadget (DaggerLibrary.library G) 0 1)
    (Q : Fin r → Gadget (DaggerLibrary.library G) 0 1)
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n)
    (a b c : Bool) :
    (ternaryContract T P Q inputOrder outputOrder).matrix
        (retainedBits a b ∘ finTwoEquiv) (fun _ => c) =
      ternaryContractCoefficients (ternaryTensor T inputOrder outputOrder)
        (fun i => (boundaryWeights P Q i false, boundaryWeights P Q i true)) a b c := by
  rw [ternaryContract_matrix]
  unfold ternaryContractCoefficients boundaryContract
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin r) (Fin p) Bool).symm]
  simp only [Fintype.sum_prod_type, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk,
    ternaryTensor, boundaryWeights, Sum.elim_inl, Sum.elim_inr, Fintype.prod_sum_type]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro x hx
  have ho : (∏ i, if u i then star ((Q i).matrix (fun _ => true) Fin.elim0)
      else star ((Q i).matrix (fun _ => false) Fin.elim0)) =
      ∏ i, star ((Q i).matrix (fun _ => u i) Fin.elim0) := by
    apply Finset.prod_congr rfl
    intro i hi
    cases u i <;> rfl
  have hi : (∏ i, if x i then (P i).matrix (fun _ => true) Fin.elim0
      else (P i).matrix (fun _ => false) Fin.elim0) =
      ∏ i, (P i).matrix (fun _ => x i) Fin.elim0 := by
    apply Finset.prod_congr rfl
    intro i hi
    cases x i <;> rfl
  apply Eq.trans (mul_assoc _ _ _)
  apply congrArg (fun z : ℂ =>
    T.matrix (join u (retainedBits a b ∘ finTwoEquiv) ∘ outputOrder.symm)
      (join x (fun _ => c) ∘ inputOrder.symm) * z)
  exact congrArg₂ (fun a b : ℂ => a * b) ho.symm hi.symm

private def unitFinOne : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv u := by cases u; rfl
  right_inv i := Subsingleton.elim _ _

/-- Pair coordinates (first output,input), with second output a spectator. -/
def ternaryPairOrder (α β : Type*) : Bool ⊕ (Unit ⊕ (α ⊕ β)) ≃ (α ⊕ Bool) ⊕ (β ⊕ Unit) where
  toFun
    | .inl false => .inl (.inr false)
    | .inl true => .inr (.inr ())
    | .inr (.inl _) => .inl (.inr true)
    | .inr (.inr (.inl a)) => .inl (.inl a)
    | .inr (.inr (.inr b)) => .inr (.inl b)
  invFun
    | .inl (.inl a) => .inr (.inr (.inl a))
    | .inl (.inr false) => .inl false
    | .inl (.inr true) => .inr (.inl ())
    | .inr (.inl b) => .inr (.inr (.inr b))
    | .inr (.inr _) => .inl true
  left_inv s := by
    rcases s with b | (u | (a | b))
    · cases b <;> rfl
    · cases u; rfl
    · rfl
    · rfl
  right_inv s := by
    rcases s with (a | b) | (b | u)
    · rfl
    · cases b <;> rfl
    · rfl
    · cases u; rfl

/-- Ordered output/input boundary split before choosing a retained pair. -/
def ternarySplitPorts {m n p r : ℕ}
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n) :
    (Fin r ⊕ Bool) ⊕ (Fin p ⊕ Unit) ≃ Fin n ⊕ Fin m :=
  Equiv.sumCongr
    (((Equiv.sumCongr (Equiv.refl _) finTwoEquiv.symm).trans finSumFinEquiv).trans outputOrder)
    (((Equiv.sumCongr (Equiv.refl _) unitFinOne).trans finSumFinEquiv).trans inputOrder)

def ternaryFirstPorts {m n p r : ℕ}
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n) :
    Bool ⊕ (Unit ⊕ (Fin r ⊕ Fin p)) ≃ Fin n ⊕ Fin m :=
  (ternaryPairOrder (Fin r) (Fin p)).trans (ternarySplitPorts inputOrder outputOrder)

@[simp] theorem ternaryFirstPorts_first {m n p r : ℕ}
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n) :
    ternaryFirstPorts inputOrder outputOrder (.inl false) = .inl (outputOrder (right r 2 0)) := rfl
@[simp] theorem ternaryFirstPorts_third {m n p r : ℕ}
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n) :
    ternaryFirstPorts inputOrder outputOrder (.inl true) = .inr (inputOrder (right p 1 0)) := rfl
@[simp] theorem ternaryFirstPorts_second {m n p r : ℕ}
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n) :
    ternaryFirstPorts inputOrder outputOrder (.inr (.inl ())) = .inl (outputOrder (right r 2 1)) := rfl
@[simp] theorem ternaryFirstPorts_output {m n p r : ℕ}
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n) (i : Fin r) :
    ternaryFirstPorts inputOrder outputOrder (.inr (.inr (.inl i))) =
      .inl (outputOrder (left r 2 i)) := rfl
@[simp] theorem ternaryFirstPorts_input {m n p r : ℕ}
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n) (i : Fin p) :
    ternaryFirstPorts inputOrder outputOrder (.inr (.inr (.inr i))) =
      .inr (inputOrder (left p 1 i)) := rfl

/-- First retained-output/input symbolic tensor is exactly reordered Choi. -/
theorem ternaryFirstThird_choi {G : Library} {m n p r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n)
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n) :
    ternaryFirstThird (ternaryTensor T inputOrder outputOrder) = fun s =>
      ChoiInputSpecialization.choiTensor T.matrix
        (s ∘ (ternaryFirstPorts inputOrder outputOrder).symm) := by
  funext s
  unfold ternaryFirstThird ternaryTensor ChoiInputSpecialization.choiTensor
  congr 1
  · funext i
    obtain ⟨j,rfl⟩ := outputOrder.surjective i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, join, Fin.append_left]
      have he := (ternaryFirstPorts inputOrder outputOrder).symm_apply_apply (.inr (.inr (.inl k)))
      exact congrArg s he.symm
    · fin_cases k <;>
        simp only [Function.comp_apply, Equiv.symm_apply_apply, join, Fin.append_right,
          retainedBits, finTwoEquiv]
      · have he := (ternaryFirstPorts inputOrder outputOrder).symm_apply_apply (.inl false)
        exact congrArg s he.symm
      · have he := (ternaryFirstPorts inputOrder outputOrder).symm_apply_apply (.inr (.inl ()))
        exact congrArg s he.symm
  · funext i
    obtain ⟨j,rfl⟩ := inputOrder.surjective i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, join, Fin.append_left]
      have he := (ternaryFirstPorts inputOrder outputOrder).symm_apply_apply (.inr (.inr (.inr k)))
      exact congrArg s he.symm
    · have hk : k = 0 := Subsingleton.elim _ _
      subst k
      simp only [Function.comp_apply, Equiv.symm_apply_apply, join, Fin.append_right]
      have he := (ternaryFirstPorts inputOrder outputOrder).symm_apply_apply (.inl true)
      exact congrArg s he.symm

theorem ternaryFirstThird_symbolic_ne_zero {G : Library} {m n p r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n)
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n)
    (h : symbolicMinor (.inl (outputOrder (right r 2 0)) : Fin n ⊕ Fin m)
      (.inr (inputOrder (right p 1 0))) (by simp)
      (tensorPolynomial (ChoiInputSpecialization.choiTensor T.matrix)) ≠ 0) :
    symbolicDet (tensorPolynomial (ternaryFirstThird (ternaryTensor T inputOrder outputOrder))) ≠ 0 := by
  rw [ternaryFirstThird_choi, tensorPolynomial_equiv]
  exact symbolicDet_rename_ne_zero (ternaryFirstPorts inputOrder outputOrder) _ h

/-- Pair coordinates (second output,input), with first output a spectator. -/
def ternaryPairOrderSecond (α β : Type*) : Bool ⊕ (Unit ⊕ (α ⊕ β)) ≃ (α ⊕ Bool) ⊕ (β ⊕ Unit) where
  toFun
    | .inl false => .inl (.inr true)
    | .inl true => .inr (.inr ())
    | .inr (.inl _) => .inl (.inr false)
    | .inr (.inr (.inl a)) => .inl (.inl a)
    | .inr (.inr (.inr b)) => .inr (.inl b)
  invFun
    | .inl (.inl a) => .inr (.inr (.inl a))
    | .inl (.inr true) => .inl false
    | .inl (.inr false) => .inr (.inl ())
    | .inr (.inl b) => .inr (.inr (.inr b))
    | .inr (.inr _) => .inl true
  left_inv s := by
    rcases s with b | (u | (a | b))
    · cases b <;> rfl
    · cases u; rfl
    · rfl
    · rfl
  right_inv s := by
    rcases s with (a | b) | (b | u)
    · rfl
    · cases b <;> rfl
    · rfl
    · cases u; rfl


def ternarySecondPorts {m n p r : ℕ}
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n) :
    Bool ⊕ (Unit ⊕ (Fin r ⊕ Fin p)) ≃ Fin n ⊕ Fin m :=
  (ternaryPairOrderSecond (Fin r) (Fin p)).trans (ternarySplitPorts inputOrder outputOrder)

@[simp] theorem ternarySecondPorts_second {m n p r : ℕ}
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n) :
    ternarySecondPorts inputOrder outputOrder (.inl false) = .inl (outputOrder (right r 2 1)) := rfl
@[simp] theorem ternarySecondPorts_third {m n p r : ℕ}
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n) :
    ternarySecondPorts inputOrder outputOrder (.inl true) = .inr (inputOrder (right p 1 0)) := rfl
@[simp] theorem ternarySecondPorts_first {m n p r : ℕ}
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n) :
    ternarySecondPorts inputOrder outputOrder (.inr (.inl ())) = .inl (outputOrder (right r 2 0)) := rfl
@[simp] theorem ternarySecondPorts_output {m n p r : ℕ}
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n) (i : Fin r) :
    ternarySecondPorts inputOrder outputOrder (.inr (.inr (.inl i))) =
      .inl (outputOrder (left r 2 i)) := rfl
@[simp] theorem ternarySecondPorts_input {m n p r : ℕ}
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n) (i : Fin p) :
    ternarySecondPorts inputOrder outputOrder (.inr (.inr (.inr i))) =
      .inr (inputOrder (left p 1 i)) := rfl

/-- Second retained-output/input symbolic tensor is exactly reordered Choi. -/
theorem ternarySecondThird_choi {G : Library} {m n p r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n)
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n) :
    ternarySecondThird (ternaryTensor T inputOrder outputOrder) = fun s =>
      ChoiInputSpecialization.choiTensor T.matrix
        (s ∘ (ternarySecondPorts inputOrder outputOrder).symm) := by
  funext s
  unfold ternarySecondThird ternaryTensor ChoiInputSpecialization.choiTensor
  congr 1
  · funext i
    obtain ⟨j,rfl⟩ := outputOrder.surjective i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, join, Fin.append_left]
      have he := (ternarySecondPorts inputOrder outputOrder).symm_apply_apply (.inr (.inr (.inl k)))
      exact congrArg s he.symm
    · fin_cases k <;>
        simp only [Function.comp_apply, Equiv.symm_apply_apply, join, Fin.append_right,
          retainedBits, finTwoEquiv]
      · have he := (ternarySecondPorts inputOrder outputOrder).symm_apply_apply (.inr (.inl ()))
        exact congrArg s he.symm
      · have he := (ternarySecondPorts inputOrder outputOrder).symm_apply_apply (.inl false)
        exact congrArg s he.symm
  · funext i
    obtain ⟨j,rfl⟩ := inputOrder.surjective i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, join, Fin.append_left]
      have he := (ternarySecondPorts inputOrder outputOrder).symm_apply_apply (.inr (.inr (.inr k)))
      exact congrArg s he.symm
    · have hk : k = 0 := Subsingleton.elim _ _
      subst k
      simp only [Function.comp_apply, Equiv.symm_apply_apply, join, Fin.append_right]
      have he := (ternarySecondPorts inputOrder outputOrder).symm_apply_apply (.inl true)
      exact congrArg s he.symm

theorem ternarySecondThird_symbolic_ne_zero {G : Library} {m n p r : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n)
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n)
    (h : symbolicMinor (.inl (outputOrder (right r 2 1)) : Fin n ⊕ Fin m)
      (.inr (inputOrder (right p 1 0))) (by simp)
      (tensorPolynomial (ChoiInputSpecialization.choiTensor T.matrix)) ≠ 0) :
    symbolicDet (tensorPolynomial (ternarySecondThird (ternaryTensor T inputOrder outputOrder))) ≠ 0 := by
  rw [ternarySecondThird_choi, tensorPolynomial_equiv]
  exact symbolicDet_rename_ne_zero (ternarySecondPorts inputOrder outputOrder) _ h

end AmplitudeNorm.CompactUnary
