import AmplitudeNorm.CoherentControlRecoveryProductEigenvector

/-! Rank-one commutation turns the derived sector identities into exact
vector eigen-relations, without a new simple-eigenspace assumption. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
variable {β : Type*} [Fintype β]

def rayOuter (v : β → ℂ) : Matrix β β ℂ := fun x y => v x*star (v y)

theorem rayOuter_hermitian (v : β → ℂ) : (rayOuter v).IsHermitian := by
  ext x y
  simp [rayOuter,Matrix.conjTranspose_apply,mul_comm]

/-- Every matrix commuting with a nonzero rank-one ray operator acts by a
scalar on that ray. This is proved from a single nonzero column. -/
theorem rayOuter_commute_eigen (v : β → ℂ) (hv : v ≠ 0) (T : Matrix β β ℂ)
    (hc : T*rayOuter v=rayOuter v*T) : ∃ z : ℂ, T.mulVec v=z • v := by
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hv (funext hn)
  have hr : star (v j) ≠ 0 := star_ne_zero.mpr hj
  let c := ∑ k, star (v k)*T k j
  refine ⟨c/star (v j),?_⟩
  funext x
  have he := congrArg (fun M : Matrix β β ℂ => M x j) hc
  have hcoord : T.mulVec v x * star (v j)=v x*c := by
    calc
      _ = ∑ k, T x k*(v k*star (v j)) := by
        simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]
      _ = ∑ k, (v x*star (v k))*T k j := by
        simpa only [Matrix.mul_apply,rayOuter] using he
      _ = _ := by simp only [c,Finset.mul_sum,mul_assoc]
  change T.mulVec v x=(c/star (v j))*v x
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hr).mpr
  simpa only [mul_comm] using hcoord

/-- A Hermitian operator with a real eigenvalue commutes with the exact
rank-one operator of its eigenvector. -/
theorem rayOuter_commute_of_real_eigen (T : Matrix β β ℂ) (ht : T.IsHermitian)
    (v : β → ℂ) (r : ℝ) (hv : T.mulVec v=(r : ℂ) • v) :
    T*rayOuter v=rayOuter v*T := by
  have hleft : T*rayOuter v=(r : ℂ) • rayOuter v := by
    ext x y
    have he := congrFun hv x
    change (∑ k, T x k*v k)=(r : ℂ)*v x at he
    simp only [Matrix.mul_apply,rayOuter,Matrix.smul_apply,smul_eq_mul,← mul_assoc,
      ← Finset.sum_mul,he]
  have hright := congrArg Matrix.conjTranspose hleft
  simp only [Matrix.conjTranspose_mul,ht.eq,(rayOuter_hermitian v).eq,
    Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal] at hright
  exact hleft.trans hright.symm

/-- An idempotent commuting with a rank-one ray either kills it or fixes it. -/
theorem projection_ray_dichotomy (v : β → ℂ) (hv : v ≠ 0) (P : Matrix β β ℂ)
    (hPP : P*P=P) (hc : P*rayOuter v=rayOuter v*P) :
    P.mulVec v=0 ∨ P.mulVec v=v := by
  obtain ⟨z,hz⟩ := rayOuter_commute_eigen v hv P hc
  have he := congrArg (fun w : β → ℂ => P.mulVec w) hz
  rw [Matrix.mulVec_mulVec,hPP,Matrix.mulVec_smul,hz,smul_smul] at he
  have hscalar : z=z*z := by
    by_contra hn
    have hzero : (z-z*z) • v=0 := by rw [sub_smul,he,sub_self]
    exact hv ((smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hn))
  have hp : z*(z-1)=0 := by linear_combination -hscalar
  rcases mul_eq_zero.mp hp with h0 | h1
  · exact Or.inl (by simpa only [h0,zero_smul] using hz)
  · exact Or.inr (by simpa only [sub_eq_zero.mp h1,one_smul] using hz)

end AmplitudeNorm.CoherentControlRecovery
