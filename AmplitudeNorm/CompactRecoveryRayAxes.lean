import AmplitudeNorm.CompactRecoveryFrameEasy
import AmplitudeNorm.CompactUnaryFixedAxisFrame

/-! The six literal unary Pauli rays, retaining each exact state phase. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer CompactUnary

def unaryBitsEquiv : Bool ≃ Bits 1 where
  toFun b := fun _ => b
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i; rfl

theorem sum_unary_bits (f : Bits 1 → ℂ) :
    ∑ x, f x = f (fun _ => false) + f (fun _ => true) := by
  rw [← unaryBitsEquiv.sum_comp]
  simp only [Fintype.sum_bool, unaryBitsEquiv, Equiv.coe_fn_mk]
  exact add_comm _ _

theorem unary_eq_iff (x y : Bits 1) : x = y ↔ x 0 = y 0 := by
  constructor
  · intro h; rw [h]
  · intro h
    funext i
    fin_cases i
    exact h

theorem unary_stabilizer_of_six_rays (v : Bits 1 → ℂ) (hv : IsNormalized v)
    (h : v (fun _ => false) = 0 ∨ v (fun _ => true) = 0 ∨
      ∃ k : Fin 4, v (fun _ => true) = Complex.I ^ k.val * v (fun _ => false)) :
    IsStabilizerState v := by
  have eigen (a b : Bool) (k : Fin 4)
      (hh : (pauliMatrix (fun _ : Fin 1 => a) (fun _ => b) k).conjTranspose =
        pauliMatrix (fun _ => a) (fun _ => b) k)
      (hne : pauliMatrix (fun _ : Fin 1 => a) (fun _ => b) k ≠ 1)
      (hf : (pauliMatrix (fun _ : Fin 1 => a) (fun _ => b) k).mulVec v = v) :
      IsStabilizerState v :=
    unary_stabilizer_of_pauli v hv _ ⟨_,_,_,rfl⟩ hh hne hf
  rcases h with h | h | ⟨k,h⟩
  · apply eigen false true 2
    · ext y x
      cases hy : y 0 <;> cases hx : x 0 <;>
        norm_num [Matrix.conjTranspose_apply, pauliMatrix, unary_eq_iff, hy, hx]
    · intro he
      have hh := congrArg (fun M : QMatrix 1 => M (fun _ => false) (fun _ => false)) he
      norm_num [pauliMatrix] at hh
    · funext x
      have hx : x = fun _ => x 0 := (unary_eq_iff _ _).mpr rfl
      rw [hx]
      simp only [Matrix.mulVec, dotProduct, sum_unary_bits]
      cases hxb : x 0 <;> simp [pauliMatrix, unary_eq_iff, hxb, h]
  · apply eigen false true 0
    · ext y x
      cases hy : y 0 <;> cases hx : x 0 <;>
        norm_num [Matrix.conjTranspose_apply, pauliMatrix, unary_eq_iff, hy, hx]
    · intro he
      have hh := congrArg (fun M : QMatrix 1 => M (fun _ => true) (fun _ => true)) he
      norm_num [pauliMatrix] at hh
    · funext x
      have hx : x = fun _ => x 0 := (unary_eq_iff _ _).mpr rfl
      rw [hx]
      simp only [Matrix.mulVec, dotProduct, sum_unary_bits]
      cases hxb : x 0 <;> simp [pauliMatrix, unary_eq_iff, hxb, h]
  · apply eigen true (decide (k.val % 2 = 1)) k
    · fin_cases k <;> ext y x
      all_goals
        cases hy : y 0 <;> cases hx : x 0 <;>
          norm_num [Matrix.conjTranspose_apply, pauliMatrix, unary_eq_iff, hy, hx]
    · intro he
      have hh := congrArg (fun M : QMatrix 1 => M (fun _ => true) (fun _ => false)) he
      have hp : Complex.I ^ k.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
      apply hp
      simpa [pauliMatrix, unary_eq_iff] using hh
    · funext x
      have hx : x = fun _ => x 0 := (unary_eq_iff _ _).mpr rfl
      rw [hx]
      simp only [Matrix.mulVec, dotProduct, sum_unary_bits]
      fin_cases k <;> cases hxb : x 0 <;>
        simp [pauliMatrix, unary_eq_iff, hxb, h, ← mul_assoc]

end AmplitudeNorm.CompactRecovery
