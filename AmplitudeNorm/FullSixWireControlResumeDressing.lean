import AmplitudeNorm.FullSixWireControlCap
import AmplitudeNorm.DualRailExtraction

/-! Inverse-cap dressing is mathematical resource data, never an inverse physical
gate. Exact extraction identities are on all physical inputs, including noncode ones. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.FullSixWireControlResume
open FullSixWireControl
open DualRailResource ConditionalHopping CircuitTensor GadgetTensor LiveWireNetwork
open scoped BigOperators

def capCoefficient {G : Library} (β : Gadget G 2 0) (a b : Bool) : ℂ :=
  β.matrix Fin.elim0 ![a,b]

/-- R^T C is the unit odd pairing. This inverse is used only inside resource data. -/
def capDressing {G : Library} (β : Gadget G 2 0) : Matrix Bool Bool ℂ :=
  fun a b => (if a then (if b then -capCoefficient β false true else capCoefficient β false false)
    else (if b then capCoefficient β true true else -capCoefficient β true false)) / (capMatrix β).det

theorem cap_det {G : Library} (β : Gadget G 2 0) :
    (capMatrix β).det = capCoefficient β false false * capCoefficient β true true -
      capCoefficient β false true * capCoefficient β true false := by
  rw [Matrix.det_fin_two]
  rfl

theorem capDressing_contract {G : Library} (β : Gadget G 2 0) (hβ : (capMatrix β).det ≠ 0)
    (b x : Bool) : ∑ a : Bool, capCoefficient β a x * capDressing β a b =
      DualRail.oddCap 1 1 (b,x) := by
  cases b <;> cases x <;>
    simp only [capDressing,DualRail.oddCap,Fintype.sum_bool, Bool.false_eq_true,
      Bool.true_eq_false,ite_true,ite_false]
  all_goals field_simp [hβ]
  all_goals rw [cap_det]
  all_goals ring

theorem capDressing_algebraic {G : Library} (β : Gadget G 2 0) (a b : Bool) :
    IsAlgebraic ℚ (capDressing β a b) := by
  have hc (a b : Bool) : IsAlgebraic ℚ (capCoefficient β a b) := β.matrix_isAlgebraic _ _
  have hd : IsAlgebraic ℚ ((capMatrix β).det) := by
    rw [cap_det]
    exact ((hc false false).mul (hc true true)).sub ((hc false true).mul (hc true false))
  unfold capDressing
  apply CliffordAlgebraic.algebraic_div _ hd
  split_ifs <;> first | exact hc _ _ | exact (hc _ _).neg

def inputResourceWire : Shape → Fin 6 → Bool
  | .unary => ![false,false,true,true,false,false]
  | .copy => ![false,false,false,false,true,true]
  | .binary => ![false,false,true,true,true,true]

def dressing (s : Shape) (R : Matrix Bool Bool ℂ) : QMatrix 6 :=
  productMatrix (fun i => if inputResourceWire s i then R else 1)

def extractionFactors {G : Library} (s : Shape) (β : Gadget G 2 0) :
    Bits (2*s.outputs) → Bits (2*s.inputs) → Fin 6 → Bool → ℂ :=
  match s with
  | .unary => fun y x => ![fun b => if y 0=b then 1 else 0,fun b => if y 1=b then 1 else 0,
      fun b => capCoefficient β b (x 0),fun b => capCoefficient β b (x 1),
      fun b => if false=b then 1 else 0,fun b => if true=b then 1 else 0]
  | .copy => fun y x => ![fun b => if y 0=b then 1 else 0,fun b => if y 1=b then 1 else 0,
      fun b => if y 2=b then 1 else 0,fun b => if y 3=b then 1 else 0,
      fun b => capCoefficient β b (x 0),fun b => capCoefficient β b (x 1)]
  | .binary => fun y x => ![fun b => if y 0=b then 1 else 0,fun b => if y 1=b then 1 else 0,
      fun b => capCoefficient β b (x 0),fun b => capCoefficient β b (x 1),
      fun b => capCoefficient β b (x 2),fun b => capCoefficient β b (x 3)]

def unaryRoute : Equiv.Perm (Fin 8) := Equiv.ofBijective ![0,1,2,6,3,7,4,5] (by decide)
def copyRoute : Equiv.Perm (Fin 8) := Equiv.ofBijective ![0,1,2,3,4,6,5,7] (by decide)
def binaryRoute : Equiv.Perm (Fin 10) := Equiv.ofBijective ![0,1,2,6,3,7,4,8,5,9] (by decide)

@[simp] theorem unaryRoute_apply (i : Fin 8) : unaryRoute i = ![0,1,2,6,3,7,4,5] i := rfl
@[simp] theorem copyRoute_apply (i : Fin 8) : copyRoute i = ![0,1,2,3,4,6,5,7] i := rfl
@[simp] theorem binaryRoute_apply (i : Fin 10) : binaryRoute i = ![0,1,2,6,3,7,4,8,5,9] i := rfl

theorem unaryRoute_join (w : Bits 6) (x : Bits 2) :
    join w x ∘ unaryRoute = ![w 0,w 1,w 2,x 0,w 3,x 1,w 4,w 5] := by
  funext i; fin_cases i <;> rfl

theorem copyRoute_join (w : Bits 6) (x : Bits 2) :
    join w x ∘ copyRoute = ![w 0,w 1,w 2,w 3,w 4,x 0,w 5,x 1] := by
  funext i; fin_cases i <;> rfl

theorem binaryRoute_join (w : Bits 6) (x : Bits 4) :
    join w x ∘ binaryRoute = ![w 0,w 1,w 2,x 0,w 3,x 1,w 4,x 2,w 5,x 3] := by
  funext i; fin_cases i <;> rfl

theorem unaryRoute_join_apply (w : Bits 6) (x : Bits 2) (i : Fin 8) :
    join w x (unaryRoute i) = ![w 0,w 1,w 2,x 0,w 3,x 1,w 4,w 5] i := congrFun (unaryRoute_join w x) i

theorem copyRoute_join_apply (w : Bits 6) (x : Bits 2) (i : Fin 8) :
    join w x (copyRoute i) = ![w 0,w 1,w 2,w 3,w 4,x 0,w 5,x 1] i := congrFun (copyRoute_join w x) i

theorem binaryRoute_join_apply (w : Bits 6) (x : Bits 4) (i : Fin 10) :
    join w x (binaryRoute i) = ![w 0,w 1,w 2,x 0,w 3,x 1,w 4,x 2,w 5,x 3] i := congrFun (binaryRoute_join w x) i

def literalExtractor {G : Library} (s : Shape) (β : Gadget G 2 0) :
    Gadget G (6+2*s.inputs) (2*s.outputs) :=
  match s with
  | .unary => (show Gadget G 8 2 from reindex (tensor (GadgetNetwork.identity G 2)
      (tensor β (tensor β (postselect G ![false,true])))) unaryRoute (Equiv.refl _))
  | .copy => (show Gadget G 8 4 from reindex (tensor (GadgetNetwork.identity G 4) (tensor β β)) copyRoute (Equiv.refl _))
  | .binary => (show Gadget G 10 2 from reindex (tensor (GadgetNetwork.identity G 2)
      (tensor β (tensor β (tensor β β)))) binaryRoute (Equiv.refl _))

theorem literalExtractor_eq {G : Library} (s : Shape) (β : Gadget G 2 0) :
    literalExtractor s β = extractor s β := by cases s <;> rfl

set_option maxHeartbeats 400000 in
theorem extractor_as_product {G : Library} (s : Shape) (β : Gadget G 2 0)
    (y : Bits (2*s.outputs)) (x : Bits (2*s.inputs)) (w : Bits 6) :
    (extractor s β).matrix y (join w x) = ∏ i, extractionFactors s β y x i (w i) := by
  have hb (e : Bits 0) (v : Bits 2) : β.matrix e v = capCoefficient β (v 0) (v 1) := by
    have he : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
    rw [Subsingleton.elim e Fin.elim0,he]
    rfl
  rw [← literalExtractor_eq]
  cases s
  all_goals simp only [literalExtractor,reindex_matrix,tensor_matrix,matrixTensor,
    GadgetNetwork.identity_matrix,Matrix.one_apply,hb,postselect_matrix]
  all_goals simp [extractionFactors,Fin.prod_univ_succ,Function.comp_def,left,right,
    funext_iff,Fin.forall_fin_succ,ite_and]
  · change (if w 4 = false then if w 5 = true then if y 0 = w 0 then
      if y 1 = w 1 then capCoefficient β (w 2) (x 0) * capCoefficient β (w 3) (x 1)
      else 0 else 0 else 0 else 0) = _
    split_ifs <;> simp_all
  · change (if y 0 = w 0 then if y 1 = w 1 then if y 2 = w 2 then
      if y 3 = w 3 then capCoefficient β (w 4) (x 0) * capCoefficient β (w 5) (x 1)
      else 0 else 0 else 0 else 0) = _
    split_ifs <;> simp_all
  · change (if y 0 = w 0 then if y 1 = w 1 then capCoefficient β (w 2) (x 0) *
      (capCoefficient β (w 3) (x 1) * (capCoefficient β (w 4) (x 2) * capCoefficient β (w 5) (x 3)))
      else 0 else 0) = _
    split_ifs <;> simp_all

/-- Product factorization keeps all 64 resource coordinates exact. -/
theorem extractor_dressing_column {G : Library} (s : Shape) (β : Gadget G 2 0)
    (R : Matrix Bool Bool ℂ) (y : Bits (2*s.outputs)) (x : Bits (2*s.inputs)) (u : Bits 6) :
    (∑ w : Bits 6, (extractor s β).matrix y (join w x) * dressing s R w u) =
      ∏ i, ∑ b : Bool, extractionFactors s β y x i b *
        (if inputResourceWire s i then R else 1) b (u i) := by
  simp only [extractor_as_product,dressing,productMatrix,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i b => extractionFactors s β y x i b *
    (if inputResourceWire s i then R else 1) b (u i))).symm

theorem oddCap_unit (a b : Bool) : DualRail.oddCap (1 : ℂ) 1 (a,b) =
    if b = !a then 1 else 0 := by cases a <;> cases b <;> rfl

/-- The dressed original basis resources reproduce exact odd-cap extraction,
without requiring any odd zero pattern in the actual cap. -/
theorem extractor_dressed_basis {G : Library} (s : Shape) (β : Gadget G 2 0)
    (hβ : (capMatrix β).det ≠ 0) (z : Logical s)
    (y : Bits (2*s.outputs)) (x : Bits (2*s.inputs)) :
    (∑ w : Bits 6, (extractor s β).matrix y (join w x) * dressing s (capDressing β) w (basisWord s z)) =
      if y=outputCode s z.1 ∧ x=inputCode s z.2 then 1 else 0 := by
  rw [extractor_dressing_column]
  cases s
  all_goals simp only [Fin.prod_univ_succ,Fin.prod_univ_zero]
  all_goals simp only [extractionFactors,inputResourceWire,basisWord,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Fin.isValue,Bool.false_eq_true,ite_true,ite_false]
  all_goals simp only [capDressing_contract β hβ,Matrix.one_apply]
  all_goals simp [oddCap_unit,outputCode,inputCode,funext_iff,Shape.inputs,Shape.outputs,
    Fin.forall_fin_succ,Finset.sum_ite_eq',Finset.sum_ite_eq,ite_and]
  all_goals split_ifs <;> simp_all

/-- The exact unnormalized resource for an arbitrary nonsingular actual cap. -/
def dressedRaw {G : Library} (s : Shape) (M : Operator s) (β : Gadget G 2 0) : Bits 6 → ℂ :=
  (dressing s (capDressing β)).mulVec (raw s M)

theorem dressedRaw_extraction {G : Library} (s : Shape) (M : Operator s)
    (β : Gadget G 2 0) (hβ : (capMatrix β).det ≠ 0) :
    PhysicalExtraction.gadgetExtracted (extractor s β) (WithLp.toLp 2 (dressedRaw s M β)) = encoded s M := by
  classical
  ext y x
  have hr (w : Bits 6) : dressedRaw s M β w =
      ∑ z : Logical s, dressing s (capDressing β) w (basisWord s z) * M z.1 z.2 := by
    simp only [dressedRaw,Matrix.mulVec,dotProduct,raw,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change (∑ w : Bits 6, (extractor s β).matrix y (join w x) * dressedRaw s M β w) = encoded s M y x
  simp only [hr,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,extractor_dressed_basis s β hβ,encoded]
  apply Finset.sum_congr rfl
  intro z hz
  split_ifs <;> simp

end AmplitudeNorm.FullSixWireControlResume
