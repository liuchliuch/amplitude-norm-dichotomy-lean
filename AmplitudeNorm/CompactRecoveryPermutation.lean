import AmplitudeNorm.CompactRecoveryPurePreparation

/-! Boundary permutations preserve literal stabilizer states; they do not
require a native SWAP gate. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer CircuitUnitarity
variable {n : ℕ}

def bitsPermutation (e : Equiv.Perm (Fin n)) : Equiv.Perm (Bits n) where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem permutation_lift_mulVec (e : Equiv.Perm (Fin n)) (A : QMatrix n) (v : Bits n → ℂ) :
    (liftMatrix e.toEmbedding A).mulVec (fun x => v (x ∘ e)) =
      fun x => A.mulVec v (x ∘ e) := by
  funext x
  have ho (y : Bits n) : SameOutside e.toEmbedding x y := by
    intro i hi
    exact False.elim (hi ⟨e.symm i, e.apply_symm_apply i⟩)
  simp only [Matrix.mulVec, dotProduct, liftMatrix, ho, ite_true, Equiv.coe_toEmbedding]
  exact Equiv.sum_comp (bitsPermutation e) (fun y => A (x ∘ e) y * v y)

theorem normalized_permutation (e : Equiv.Perm (Fin n)) (v : Bits n → ℂ)
    (hv : IsNormalized v) : IsNormalized (fun x => v (x ∘ e)) := by
  unfold IsNormalized at *
  exact (Equiv.sum_comp (bitsPermutation e) (fun y => Complex.normSq (v y))).trans hv

theorem stabilizer_permutation (e : Equiv.Perm (Fin n)) (v : Bits n → ℂ)
    (hv : IsStabilizerState v) : IsStabilizerState (fun x => v (x ∘ e)) := by
  obtain ⟨hn,S,hS,hfix⟩ := hv
  refine ⟨normalized_permutation e v hn, S.lift e.toEmbedding, ?_, ?_⟩
  · rw [S.lift_card, hS]
  · intro P hP
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hP
    rw [permutation_lift_mulVec, hfix Q hQ]

theorem stabilizer_permutation_iff (e : Equiv.Perm (Fin n)) (v : Bits n → ℂ) :
    IsStabilizerState (fun x => v (x ∘ e)) ↔ IsStabilizerState v := by
  constructor
  · intro h
    have he := stabilizer_permutation e.symm _ h
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using he
  · exact stabilizer_permutation e v

theorem stabilizer_rotate_iff (v : Bits (n+1) → ℂ) :
    IsStabilizerState (rotateState v) ↔ IsStabilizerState v :=
  stabilizer_permutation_iff (finRotate (n+1)) v

end AmplitudeNorm.CompactRecovery
