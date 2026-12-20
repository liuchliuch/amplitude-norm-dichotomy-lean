import AmplitudeNorm.CoherentPencilRecoveryNative
import AmplitudeNorm.CompactUnaryActualTernary
import AmplitudeNorm.CoherentControlRecoveryOrderedPositions

/-! An ordered symbolic pencil with the free input immediately before the
last live input and the live output last. All other labels are literal ports. -/
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentPencilRecovery
open MvPolynomial CompactUnary StateTensorPolynomial TensorFactorMinor CompactBoundary
open ChoiInputSpecialization CircuitTensor

def unitPort : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv u := by cases u; rfl
  right_inv i := Subsingleton.elim _ _

def orderedPencilGrouping (m : ℕ) :
    Bool ⊕ (Unit ⊕ (Fin (m+1) ⊕ Fin m)) ≃
      (Fin (m+1) ⊕ Unit) ⊕ (Fin m ⊕ Bool) where
  toFun
    | .inl false => .inr (.inr false)
    | .inl true => .inl (.inr ())
    | .inr (.inl _) => .inr (.inr true)
    | .inr (.inr (.inl p)) => .inl (.inl p)
    | .inr (.inr (.inr p)) => .inr (.inl p)
  invFun
    | .inl (.inl p) => .inr (.inr (.inl p))
    | .inl (.inr _) => .inl true
    | .inr (.inl p) => .inr (.inr (.inr p))
    | .inr (.inr false) => .inl false
    | .inr (.inr true) => .inr (.inl ())
  left_inv p := by rcases p with b | (u | (p | p)); cases b <;> rfl; cases u; rfl; rfl; rfl
  right_inv p := by rcases p with (p | u) | (p | b); rfl; cases u; rfl; rfl; cases b <;> rfl

def orderedPencilPorts {n m : ℕ} (I O : Fin (m+2) ≃ Fin n) :
    Bool ⊕ (Unit ⊕ (Fin (m+1) ⊕ Fin m)) ≃ Fin n ⊕ Fin n :=
  (orderedPencilGrouping m).trans (Equiv.sumCongr
    (((Equiv.sumCongr (Equiv.refl _) unitPort).trans finSumFinEquiv).trans O)
    (((Equiv.sumCongr (Equiv.refl _) finTwoEquiv.symm).trans finSumFinEquiv).trans I))

@[simp] theorem orderedPencilPorts_free {n m : ℕ} (I O : Fin (m+2) ≃ Fin n) :
    orderedPencilPorts I O (.inl false)=.inr (I (right m 2 0)) := rfl
@[simp] theorem orderedPencilPorts_output {n m : ℕ} (I O : Fin (m+2) ≃ Fin n) :
    orderedPencilPorts I O (.inl true)=.inl (O (right (m+1) 1 0)) := rfl
@[simp] theorem orderedPencilPorts_live {n m : ℕ} (I O : Fin (m+2) ≃ Fin n) :
    orderedPencilPorts I O (.inr (.inl ()))=.inr (I (right m 2 1)) := rfl
@[simp] theorem orderedPencilSecond_free {n m : ℕ} (I O : Fin (m+2) ≃ Fin n) :
    ((swapFirstTwo _).trans (orderedPencilPorts I O)) (.inl false)=.inr (I (right m 2 1)) := rfl
@[simp] theorem orderedPencilSecond_output {n m : ℕ} (I O : Fin (m+2) ≃ Fin n) :
    ((swapFirstTwo _).trans (orderedPencilPorts I O)) (.inl true)=.inl (O (right (m+1) 1 0)) := rfl

def orderedPencilTensor {n m : ℕ} (U : QMatrix n) (I O : Fin (m+2) ≃ Fin n) :
    Bool → Bool → Bool → ((Fin (m+1) ⊕ Fin m) → Bool) → ℂ := fun a b c s =>
  choiTensor U ((Sum.elim (retainedBits a c) (Sum.elim (fun _ => b) s)) ∘
    (orderedPencilPorts I O).symm)

theorem orderedPencilTensor_first {n m : ℕ} (U : QMatrix n) (I O : Fin (m+2) ≃ Fin n) :
    ternaryFirstThird (orderedPencilTensor U I O)=
      fun s => choiTensor U (s ∘ (orderedPencilPorts I O).symm) := by
  funext s
  apply congrArg (choiTensor U)
  funext p
  simp only [ternaryFirstThird,orderedPencilTensor,Function.comp_apply]
  rcases (orderedPencilPorts I O).symm p with b | (u | q)
  · cases b <;> rfl
  · cases u; rfl
  · rfl

theorem orderedPencilTensor_second {n m : ℕ} (U : QMatrix n) (I O : Fin (m+2) ≃ Fin n) :
    ternarySecondThird (orderedPencilTensor U I O)=
      fun s => choiTensor U (s ∘ ((swapFirstTwo _).trans (orderedPencilPorts I O)).symm) := by
  funext s
  apply congrArg (choiTensor U)
  funext p
  simp only [ternarySecondThird,orderedPencilTensor,Function.comp_apply,Equiv.symm_trans_apply]
  rcases (orderedPencilPorts I O).symm p with b | (u | q)
  · cases b <;> rfl
  · cases u; rfl
  · rfl

theorem orderedPencilTensor_apply {n m : ℕ} (U : QMatrix n)
    (I O : Fin (m+2) ≃ Fin n) (a b c : Bool) (s : (Fin (m+1) ⊕ Fin m) → Bool) :
    orderedPencilTensor U I O a b c s=
      U (join (fun i => s (.inl i)) (fun _ : Fin 1 => c) ∘ O.symm)
        (join (fun i => s (.inr i)) (retainedBits a b ∘ finTwoEquiv) ∘ I.symm) := by
  unfold orderedPencilTensor choiTensor
  congr 1
  · funext i
    obtain ⟨j,rfl⟩ := O.surjective i
    refine Fin.addCases (m := m+1) (n := 1) (fun k => ?_) (fun k => ?_) j
    · have he := (orderedPencilPorts I O).symm_apply_apply (.inr (.inr (.inl k)))
      change (orderedPencilPorts I O).symm (.inl (O (left (m+1) 1 k)))=_ at he
      simp only [left,right,Function.Embedding.coeFn_mk] at he
      simp only [Function.comp_apply,he,Sum.elim_inl,Sum.elim_inr,Equiv.symm_apply_apply,
        join,Fin.append_left]
    · have hk : k=0 := Subsingleton.elim _ _
      subst k
      have he := (orderedPencilPorts I O).symm_apply_apply (.inl true)
      change (orderedPencilPorts I O).symm (.inl (O (right (m+1) 1 0)))=_ at he
      simp only [left,right,Function.Embedding.coeFn_mk] at he
      simp only [Function.comp_apply,he,Sum.elim_inl,Equiv.symm_apply_apply,
        join,Fin.append_right,retainedBits,ite_true]
  · funext i
    obtain ⟨j,rfl⟩ := I.surjective i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · have he := (orderedPencilPorts I O).symm_apply_apply (.inr (.inr (.inr k)))
      change (orderedPencilPorts I O).symm (.inr (I (left m 2 k)))=_ at he
      simp only [left,right,Function.Embedding.coeFn_mk] at he
      simp only [Function.comp_apply,he,Sum.elim_inl,Sum.elim_inr,Equiv.symm_apply_apply,
        join,Fin.append_left]
    · fin_cases k
      · have he := (orderedPencilPorts I O).symm_apply_apply (.inl false)
        change (orderedPencilPorts I O).symm (.inr (I (right m 2 0)))=_ at he
        simp only [left,right,Function.Embedding.coeFn_mk] at he
        simp only [Function.comp_apply,he,Sum.elim_inl,Equiv.symm_apply_apply,
          join,Fin.append_right,retainedBits,finTwoEquiv,ite_false,Equiv.coe_fn_mk,beq_iff_eq]
        norm_num only [Fin.mk_zero,Fin.zero_ne_one,ite_false]
        exact congrArg (Sum.elim (retainedBits a c) (Sum.elim (fun _ => b) s)) he
      · have he := (orderedPencilPorts I O).symm_apply_apply (.inr (.inl ()))
        change (orderedPencilPorts I O).symm (.inr (I (right m 2 1)))=_ at he
        simp only [left,right,Function.Embedding.coeFn_mk] at he
        simp only [Function.comp_apply,he,Sum.elim_inl,Sum.elim_inr,Equiv.symm_apply_apply,
          join,Fin.append_right,retainedBits,finTwoEquiv,ite_true,Equiv.coe_fn_mk,beq_iff_eq]
        norm_num only [Fin.mk_one,ite_true]
        exact congrArg (Sum.elim (retainedBits a c) (Sum.elim (fun _ => b) s)) he

theorem entangler_ordered_symbolic_pencil {n : ℕ} (U : QMatrix n)
    (hU : ¬IsProductPreserving U)
    (hl : U.conjTranspose*U=1) (hr : U*U.conjTranspose=1) :
    ∃ m : ℕ, ∃ I O : Fin (m+2) ≃ Fin n, ∃ z w : Bool × Bool,
      independenceMinor (orderedPencilTensor U I O) z w ≠ 0 ∧
      (∀ a ∈ (independenceMinor (orderedPencilTensor U I O) z w).support,
        ∀ p, a (p,false)+a (p,true)=2) ∧
      boundaryDet (tensorSlices (ternarySecondThird (orderedPencilTensor U I O))) ≠ 0 ∧
      (∀ a ∈ (boundaryDet (tensorSlices (ternarySecondThird
          (orderedPencilTensor U I O)))).support,
        ∀ p, a (p,false)+a (p,true)=2) := by
  obtain ⟨i,j,k,hij,_,hi,hj⟩ := entangler_two_input_triple U hU hl hr
  obtain ⟨m,I,hI,hI'⟩ := exists_pair_order i j hij
  obtain ⟨p,O,hO⟩ := exists_single_order k
  have hp : p=m+1 := by
    have he := Fintype.card_congr (I.trans O.symm)
    simp only [Fintype.card_fin] at he
    omega
  subst p
  subst i
  subst j
  subst k
  refine ⟨m,I,O,?_⟩
  apply symbolic_pencil_witness
  · rw [orderedPencilTensor_first,tensorPolynomial_equiv]
    apply symbolicDet_rename_ne_zero (orderedPencilPorts I O)
    simpa only [orderedPencilPorts_free,orderedPencilPorts_output] using hi
  · rw [orderedPencilTensor_second,tensorPolynomial_equiv]
    apply symbolicDet_rename_ne_zero ((swapFirstTwo _).trans (orderedPencilPorts I O))
    simpa only [orderedPencilSecond_free,orderedPencilSecond_output] using hj

end AmplitudeNorm.CoherentPencilRecovery
