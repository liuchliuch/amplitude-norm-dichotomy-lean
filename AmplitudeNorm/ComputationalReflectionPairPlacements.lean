import AmplitudeNorm.ComputationalReflectionPauliFamily
import AmplitudeNorm.PauliGeneratorClosure

/-! Two copies of a reference reflection with shared fresh tails and different
heads. Their translation product changes exactly the two selected heads. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflection
open CircuitTensor CircuitUnitarity CliffordPlacement PauliCentralizer PauliAlgebra PauliGeneratorClosure

def headAt (d m : ℕ) (a : Fin d) : Fin (m+1) ↪ Fin (d+m) where
  toFun := Fin.cases (left d m a) (right d m)
  inj' := by
    intro i j
    refine Fin.cases ?_ (fun k => ?_) i
    · refine Fin.cases (fun _ => rfl) (fun l h => ?_) j
      exact (Set.disjoint_left.mp (left_right_disjoint d m) ⟨a,rfl⟩ ⟨l,h.symm⟩).elim
    · refine Fin.cases (fun h => ?_) (fun l h => ?_) j
      · exact (Set.disjoint_left.mp (left_right_disjoint d m) ⟨a,h.symm⟩ ⟨k,rfl⟩).elim
      · congr 1
        exact (right d m).injective h

@[simp] theorem headAt_zero {d m : ℕ} (a : Fin d) : headAt d m a 0=left d m a := rfl
@[simp] theorem headAt_succ {d m : ℕ} (a : Fin d) (j : Fin m) :
    headAt d m a j.succ=right d m j := rfl

 theorem headAt_left_off {d m : ℕ} (a b : Fin d) (h : b ≠ a) :
    left d m b ∉ Set.range (headAt d m a) := by
  rintro ⟨j,hj⟩
  revert hj
  refine Fin.cases ?_ (fun k hk => ?_) j
  · intro he
    exact h ((left d m).injective he).symm
  · exact Set.disjoint_left.mp (left_right_disjoint d m) ⟨b,rfl⟩ ⟨k,hk⟩

 theorem headAt_extend_left {d m : ℕ} (a b : Fin d) (v : Bits (m+1)) :
    extendBits (headAt d m a) v (left d m b)=if b=a then v 0 else false := by
  classical
  by_cases h : b=a
  · subst b
    rw [if_pos rfl]
    change extendBits (headAt d m a) v (headAt d m a 0)=v 0
    exact extend_on _ _ _
  · rw [extend_off _ _ _ (headAt_left_off a b h),if_neg h]

 theorem headAt_extend_right {d m : ℕ} (a : Fin d) (v : Bits (m+1)) (j : Fin m) :
    extendBits (headAt d m a) v (right d m j)=v j.succ := extend_on _ _ j.succ

 theorem headAt_pair_translation {d m : ℕ} (a b : Fin d) (v : Bits (m+1)) (h0 : v 0=true) :
    xorBits (extendBits (headAt d m a) v) (extendBits (headAt d m b) v)=
      xorBits (singleBit (left d m a)) (singleBit (left d m b)) := by
  apply bits_ext
  · ext i
    simp only [Function.comp_apply,xorBits,headAt_extend_left,h0,singleBit]
    have ha : left d m i=left d m a ↔ i=a := (left d m).injective.eq_iff
    have hb : left d m i=left d m b ↔ i=b := (left d m).injective.eq_iff
    simp [ha,hb]
  · ext i
    have ha : right d m i ≠ left d m a := by
      intro he
      exact Set.disjoint_left.mp (left_right_disjoint d m) ⟨a,he.symm⟩ ⟨i,rfl⟩
    have hb : right d m i ≠ left d m b := by
      intro he
      exact Set.disjoint_left.mp (left_right_disjoint d m) ⟨b,he.symm⟩ ⟨i,rfl⟩
    simp [Function.comp_def,xorBits,headAt_extend_right,singleBit,ha,hb]

end AmplitudeNorm.ComputationalReflection
