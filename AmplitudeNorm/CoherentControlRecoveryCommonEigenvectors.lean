import AmplitudeNorm.CoherentControlRecoveryRayOuter

/-! Product factorization of common eigenvectors follows from the constructed
axis sectors. No product-column or sector-eigenvector premise is assumed. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentControl
namespace ConditionalFamily
variable {α I : Type*} [Fintype α] [DecidableEq α] [Fintype I]
variable (F : ConditionalFamily I α)

theorem operator_hermitian (i : I) : (F.operator i).IsHermitian := by
  change (F.operator i).conjTranspose=F.operator i
  simp only [operator,conditionalOperator,Matrix.kronecker,Matrix.conjTranspose_add,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,(F.common_hermitian i).eq,(F.projection_hermitian i).eq,
    (axisOfFrame_hermitian (F.frame i)).eq]

/-- Every nonzero real common eigenvector of the original commuting family
factors across this unary/ancillary cut, provided its full commutant is
commutative. That simple-spectrum condition is proved for circuit columns. -/
theorem common_eigenvector_product
    (hsimple : ∀ A B : BipartiteMatrix α,
      (∀ i, A*F.operator i=F.operator i*A) →
      (∀ i, B*F.operator i=F.operator i*B) → A*B=B*A)
    (v : Bool × α → ℂ) (hv : v ≠ 0) (r : I → ℝ)
    (heigen : ∀ i, (F.operator i).mulVec v=(r i : ℂ) • v) :
    ∃ a : Bool → ℂ, ∃ b : α → ℂ, ∀ x s, v (x,s)=a x*b s := by
  classical
  let L (q : F.AxisClass) := Matrix.kronecker (1 : Matrix Bool Bool ℂ) (F.classSupport q)
  have hR (i : I) : rayOuter v*F.operator i=F.operator i*rayOuter v :=
    (rayOuter_commute_of_real_eigen _ (F.operator_hermitian i) v (r i) (heigen i)).symm
  have hL (q : F.AxisClass) : L q*rayOuter v=rayOuter v*L q :=
    hsimple _ _ (F.lifted_classSupport_commute q) hR
  have hLL (q : F.AxisClass) : L q*L q=L q := by
    simp only [L,kronecker_product,Matrix.one_mul,F.classSupport_square]
  have hsum : ∑ q : F.AxisClass, L q = 1 := by
    ext ⟨a,s⟩ ⟨b,t⟩
    have he := congrArg (fun M : Matrix α α ℂ => M s t) (F.totalSupport_eq_one hsimple)
    have he' : (∑ q : F.AxisClass, F.classSupport q s t)=(1 : Matrix α α ℂ) s t := by
      simpa only [totalSupport,Matrix.sum_apply] using he
    simp only [L,Matrix.sum_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,← Finset.mul_sum,he']
    by_cases hab : a=b <;> by_cases hst : s=t <;> simp [Matrix.one_apply,hab,hst]
  obtain ⟨q,hq⟩ : ∃ q : F.AxisClass, (L q).mulVec v ≠ 0 := by
    by_contra hn
    push Not at hn
    have he : (∑ q : F.AxisClass, L q).mulVec v=0 := by
      rw [Matrix.sum_mulVec]
      simp only [hn,Finset.sum_const_zero]
    rw [hsum,Matrix.one_mulVec] at he
    exact hv he
  have hfix : (L q).mulVec v=v :=
    (projection_ray_dichotomy v hv (L q) (hLL q) (hL q)).resolve_left hq
  let T := Matrix.kronecker (F.axis (F.representative q)) (F.classSupport q)
  have hTR : T*rayOuter v=rayOuter v*T := hsimple _ _ (F.class_axis_commute q) hR
  obtain ⟨z,hz⟩ := rayOuter_commute_eigen v hv T hTR
  apply axis_eigenvector_product (F.frame (F.representative q)) (F.unitary _) v z
  have hm : localOutput (F.axis (F.representative q))*L q=T := by
    simp only [localOutput,L,T,kronecker_product,Matrix.mul_one,Matrix.one_mul]
  calc
    _ = (localOutput (F.axis (F.representative q))).mulVec ((L q).mulVec v) := by rw [hfix]
    _ = z • v := by rw [Matrix.mulVec_mulVec,hm,hz]

end ConditionalFamily
end AmplitudeNorm.CoherentControlRecovery
