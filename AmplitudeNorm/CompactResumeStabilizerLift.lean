import AmplitudeNorm.CompactResumeStabilizerExtension
import AmplitudeNorm.PauliPlacementRestriction

/-! Literal wire lifting for signed stabilizer groups and first-qubit slices.
These coordinate identities support the stabilizer-superposition construction. -/
noncomputable section
namespace AmplitudeNorm.CompactStabilizer
open PauliCentralizer PauliAlgebra CliffordStabilizers
open CircuitUnitarity CliffordPlacement PauliPlacementRestriction
variable {m n : ℕ}

 theorem liftMatrix_injective (p : Fin m ↪ Fin n) :
    Function.Injective (liftMatrix p) := by
  intro A B h
  ext y x
  have he := congrArg (fun M : QMatrix n => M (extendBits p y) (extendBits p x)) h
  simpa only [lift_entry] using he

namespace SignedGroup

def lift (S : SignedGroup m) (p : Fin m ↪ Fin n) : SignedGroup n where
  carrier := S.carrier.image (liftMatrix p)
  one_mem := Finset.mem_image.mpr ⟨1, S.one_mem, lift_one p⟩
  mul_mem := by
    intro A hA B hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.mem_image.mpr ⟨C*D, S.mul_mem C hC D hD, lift_mul p C D⟩
  pauli := by
    intro A hA
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
    exact lift_isPauli p (S.pauli C hC)
  hermitian := by
    intro A hA
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
    rw [← lift_star, S.hermitian C hC]
  minus_one_not_mem := by
    intro h
    obtain ⟨C, hC, he⟩ := Finset.mem_image.mp h
    have hm : liftMatrix p (-(1 : QMatrix m)) = -(1 : QMatrix n) := by
      rw [← neg_one_smul ℂ (1 : QMatrix m), lift_smul, lift_one, neg_one_smul]
    exact S.minus_one_not_mem ((liftMatrix_injective p (he.trans hm.symm)) ▸ hC)

theorem lift_card (S : SignedGroup m) (p : Fin m ↪ Fin n) :
    (S.lift p).carrier.card = S.carrier.card :=
  Finset.card_image_of_injective _ (liftMatrix_injective p)

end SignedGroup

def tailPorts (n : ℕ) : Fin n ↪ Fin (n+1) := ⟨Fin.succ, Fin.succ_injective n⟩

def joinState (a b : Bits n → ℂ) : Bits (n+1) → ℂ :=
  fun x => if x 0 then b (Fin.tail x) else a (Fin.tail x)

@[simp] theorem joinState_cons (a b : Bits n → ℂ) (c : Bool) (x : Bits n) :
    joinState a b (Fin.cons c x) = if c then b x else a x := by
  simp [joinState]

theorem sameOutside_tail (x y : Bits (n+1)) :
    SameOutside (tailPorts n) x y ↔ x 0 = y 0 := by
  constructor
  · intro h
    exact h 0 (by simp [tailPorts])
  · intro h i
    refine Fin.cases (fun _ => h) (fun j hi => ?_) i
    exact False.elim (hi ⟨j, rfl⟩)

def splitHead : Bits (n+1) ≃ Bool × Bits n where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv := Fin.cons_self_tail
  right_inv := by rintro ⟨b,x⟩; simp

theorem sum_head (f : Bits (n+1) → ℂ) :
    ∑ x, f x = ∑ b : Bool, ∑ x : Bits n, f (Fin.cons b x) := by
  rw [← Equiv.sum_comp splitHead.symm]
  exact Fintype.sum_prod_type _

theorem lift_tail_mulVec (M : QMatrix n) (f : Bits (n+1) → ℂ) (b : Bool) (x : Bits n) :
    (liftMatrix (tailPorts n) M).mulVec f (Fin.cons b x) =
      M.mulVec (fun y => f (Fin.cons b y)) x := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_head]
  simp only [liftMatrix, sameOutside_tail, Fin.cons_zero]
  simp only [tailPorts, Function.Embedding.coeFn_mk]
  have he (c : Bool) (y : Bits n) : Fin.cons c y ∘ Fin.succ = y := rfl
  simp only [he]
  cases b <;> simp [Fintype.sum_bool]

theorem lift_joinState (M : QMatrix n) (a b : Bits n → ℂ) :
    (liftMatrix (tailPorts n) M).mulVec (joinState a b) =
      joinState (M.mulVec a) (M.mulVec b) := by
  funext x
  rw [← Fin.cons_self_tail x, lift_tail_mulVec]
  cases hx : x 0 <;> simp only [hx, joinState_cons, Bool.false_eq_true, ite_false, ite_true]

end AmplitudeNorm.CompactStabilizer
