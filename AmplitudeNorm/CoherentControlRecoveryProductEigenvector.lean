import AmplitudeNorm.CoherentControlRecoverySectorDecomposition

/-! A normalized local axis eigenvector factors across the unary output.
This is an exact vector factorization, not an assumed product-state criterion. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentControl CoherentControlResumeConditional
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem localOutput_mulVec (V : Matrix Bool Bool ℂ) (v : Bool × α → ℂ) (a : Bool) (s : α) :
    (localOutput V).mulVec v (a,s)=∑ b : Bool, V a b*v (b,s) := by
  simp [localOutput,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply]

/-- A local normalized axis eigenvector is a simple unary/ancillary tensor.
Zero vectors are allowed and handled without choosing a nonzero coordinate. -/
theorem axis_eigenvector_product (V : Matrix Bool Bool ℂ) (hV : V*V.conjTranspose=1)
    (v : Bool × α → ℂ) (z : ℂ)
    (hv : (localOutput (axisOfFrame V)).mulVec v=z • v) :
    ∃ a : Bool → ℂ, ∃ b : α → ℂ, ∀ x s, v (x,s)=a x*b s := by
  let w := (localOutput V).mulVec v
  have hm : V*axisOfFrame V=outputZ*V := by
    unfold axisOfFrame
    simp only [← Matrix.mul_assoc,hV,Matrix.one_mul]
  have hw : (localOutput outputZ).mulVec w=z • w := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec,localOutput_mul,← hm,← localOutput_mul,
      ← Matrix.mulVec_mulVec,hv,Matrix.mulVec_smul]
  have hrow (a : Bool) (s : α) : (if a then (-1 : ℂ) else 1)*w (a,s)=z*w (a,s) := by
    have he := congrFun hw (a,s)
    simpa [localOutput_mulVec,outputZ,Matrix.diagonal_apply] using he
  have hV' : V.conjTranspose*V=1 := mul_eq_one_comm.mp hV
  have hback : (localOutput V.conjTranspose).mulVec w=v := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec,localOutput_mul,hV',localOutput_one,Matrix.one_mulVec]
  by_cases hn : ∃ s, w (false,s) ≠ 0
  · obtain ⟨s,hs⟩ := hn
    have hz : z=1 := by
      have he := hrow false s
      simp only [Bool.false_eq_true,↓reduceIte,one_mul] at he
      exact (mul_right_cancel₀ hs (by simpa only [one_mul] using he.symm))
    have ht (s : α) : w (true,s)=0 := by
      have he := hrow true s
      rw [hz] at he
      simp only [↓reduceIte,one_mul] at he
      linear_combination -he/2
    refine ⟨fun x => V.conjTranspose x false,fun s => w (false,s),?_⟩
    intro x s
    rw [← hback]
    simp [localOutput_mulVec,Fintype.sum_bool,ht]
  · push Not at hn
    refine ⟨fun x => V.conjTranspose x true,fun s => w (true,s),?_⟩
    intro x s
    rw [← hback]
    simp [localOutput_mulVec,Fintype.sum_bool,hn]

end AmplitudeNorm.CoherentControlRecovery
