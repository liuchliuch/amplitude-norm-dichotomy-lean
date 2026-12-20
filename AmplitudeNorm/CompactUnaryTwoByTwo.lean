import AmplitudeNorm.CompactUnaryBranches

/-! Two-dimensional linear algebra for the first rank-losing physical pin. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

def unaryBits : Bool ≃ Bits 1 where
  toFun b := fun _ => b
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := funext (fun i => congrArg x (Subsingleton.elim 0 i))

def unaryFin : Fin 2 ≃ Bits 1 := finTwoEquiv.trans unaryBits

theorem unary_sum (f : Bits 1 → ℂ) :
    ∑ x, f x = f (fun _ => false) + f (fun _ => true) := by
  rw [← unaryBits.sum_comp]
  simp only [Fintype.sum_bool, unaryBits, Equiv.coe_fn_mk]
  exact add_comm _ _

theorem unary_det (M : QMatrix 1) :
    M.det = M (fun _ => false) (fun _ => false) * M (fun _ => true) (fun _ => true) -
      M (fun _ => false) (fun _ => true) * M (fun _ => true) (fun _ => false) := by
  rw [← Matrix.det_submatrix_equiv_self unaryFin M, Matrix.det_fin_two]
  rfl

/-- Two singular two-dimensional children whose sum is a nonzero scalar
identity have orthogonal ranges. This is matrix algebra only. -/
theorem singular_complements_mul_zero (P Q : QMatrix 1) (c : ℂ) (hc : c ≠ 0)
    (hs : P + Q = c • 1) (hp : P.det = 0) (hq : Q.det = 0) : P * Q = 0 := by
  classical
  have he : Q = c • 1 - P := by rw [← hs]; abel
  subst Q
  rw [unary_det] at hp hq
  have hq' : (c - P (fun _ => false) (fun _ => false)) *
      (c - P (fun _ => true) (fun _ => true)) -
      P (fun _ => false) (fun _ => true) * P (fun _ => true) (fun _ => false) = 0 := by
    simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_one, mul_zero, ite_true, ite_false, zero_sub, neg_mul_neg,
      show (fun _ : Fin 1 => false) ≠ (fun _ => true) from by decide,
      show (fun _ : Fin 1 => true) ≠ (fun _ => false) from by decide] using hq
  have ht : P (fun _ => false) (fun _ => false) + P (fun _ => true) (fun _ => true) = c := by
    apply (mul_left_cancel₀ hc)
    linear_combination hp - hq'
  ext y x
  have hy : y = fun _ => y 0 := funext (fun i => congrArg y (Subsingleton.elim i 0))
  have hx : x = fun _ => x 0 := funext (fun i => congrArg x (Subsingleton.elim i 0))
  rw [hy, hx, Matrix.mul_apply, unary_sum]
  cases y 0 <;> cases x 0 <;>
    simp only [Matrix.zero_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, ite_true, ite_false, mul_one, mul_zero, zero_sub,
      show (fun _ : Fin 1 => false) ≠ (fun _ => true) from by decide,
      show (fun _ : Fin 1 => true) ≠ (fun _ => false) from by decide] <;>
    try ring_nf
  · linear_combination -P (fun _ => false) (fun _ => false) * ht + hp
  · linear_combination -P (fun _ => false) (fun _ => true) * ht
  · linear_combination -P (fun _ => true) (fun _ => false) * ht
  · linear_combination -P (fun _ => true) (fun _ => true) * ht + hp

end AmplitudeNorm.CompactUnary
