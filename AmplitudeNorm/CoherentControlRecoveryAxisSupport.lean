import AmplitudeNorm.CoherentControlRecoveryCrossAxes

/-! The same-axis support decomposition is built from the actual positive
conditional data and the proved ordered-projection agreement theorem. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open OrderedProjectionRecovery
open scoped ComplexOrder
variable {α I : Type*} [Fintype α] [DecidableEq α]

def axisUpper (C P : Matrix α α ℂ) : Matrix α α ℂ := (1/2 : ℂ) • (1+C+P)
def axisLower (C P : Matrix α α ℂ) : Matrix α α ℂ := (1/2 : ℂ) • (1+C-P)

theorem axisUpper_hermitian (C P : Matrix α α ℂ) (hc : C.IsHermitian) (hp : P.IsHermitian) :
    (axisUpper C P).IsHermitian := by
  exact ((Matrix.isHermitian_one.add hc).add hp).smul (by simp [IsSelfAdjoint])

theorem axisLower_hermitian (C P : Matrix α α ℂ) (hc : C.IsHermitian) (hp : P.IsHermitian) :
    (axisLower C P).IsHermitian := by
  exact ((Matrix.isHermitian_one.add hc).sub hp).smul (by simp [IsSelfAdjoint])

theorem axisUpper_square (C P : Matrix α α ℂ)
    (hcc : C*C=1-P) (hpp : P*P=P) (hcp : C*P=0) (hpc : P*C=0) :
    axisUpper C P * axisUpper C P = axisUpper C P := by
  simp only [axisUpper,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one,hcc,hpp,hcp,hpc]
  module

theorem axisLower_square (C P : Matrix α α ℂ)
    (hcc : C*C=1-P) (hpp : P*P=P) (hcp : C*P=0) (hpc : P*C=0) :
    axisLower C P * axisLower C P = axisLower C P := by
  simp only [axisLower,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hcc,hpp,hcp,hpc]
  module

theorem axisUpper_absorb_lower (C P : Matrix α α ℂ)
    (hcc : C*C=1-P) (hpp : P*P=P) (hcp : C*P=0) (hpc : P*C=0) :
    axisUpper C P * axisLower C P = axisLower C P := by
  simp only [axisUpper,axisLower,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hcc,hpp,hcp,hpc]
  module

theorem axis_difference (C P : Matrix α α ℂ) : axisUpper C P - axisLower C P = P := by
  unfold axisUpper axisLower
  module

theorem axis_sum (C P : Matrix α α ℂ) : axisUpper C P + axisLower C P - 1 = C := by
  unfold axisUpper axisLower
  module

theorem shifted_half_commute (A B : Matrix α α ℂ) (hab : A*B=B*A) :
    ((1/2 : ℂ) • (1+A))*((1/2 : ℂ) • (1+B)) =
      ((1/2 : ℂ) • (1+B))*((1/2 : ℂ) • (1+A)) := by
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one,hab]
  module

/-- Actual projections and their separate commutativity are derived from
commuting conditional output blocks. -/
theorem conditional_axis_orderedFamilies (C P : I → Matrix α α ℂ)
    (hc : ∀ i, (C i).IsHermitian) (hp : ∀ i, (P i).IsHermitian)
    (hcc : ∀ i, C i*C i=1-P i) (hpp : ∀ i, P i*P i=P i)
    (hcp : ∀ i, C i*P i=0) (hpc : ∀ i, P i*C i=0)
    (hplus : ∀ i j, (C i+P i)*(C j+P j)=(C j+P j)*(C i+P i))
    (hminus : ∀ i j, (C i-P i)*(C j-P j)=(C j-P j)*(C i-P i)) :
    OrderedFamilies (fun i => (axisUpper (C i) (P i)).toEuclideanLin)
      (fun i => (axisLower (C i) (P i)).toEuclideanLin) := by
  apply matrix_orderedFamilies
  · exact fun i => axisUpper_hermitian _ _ (hc i) (hp i)
  · exact fun i => axisLower_hermitian _ _ (hc i) (hp i)
  · exact fun i => axisUpper_square _ _ (hcc i) (hpp i) (hcp i) (hpc i)
  · exact fun i => axisLower_square _ _ (hcc i) (hpp i) (hcp i) (hpc i)
  · exact fun i => axisUpper_absorb_lower _ _ (hcc i) (hpp i) (hcp i) (hpc i)
  · intro i j
    simpa only [axisUpper,add_assoc] using shifted_half_commute _ _ (hplus i j)
  · intro i j
    simpa only [axisLower,sub_eq_add_neg,add_assoc] using shifted_half_commute _ _ (hminus i j)

/-- The support is the actual orthogonal-complement projection of the
agreement subspace, not an assumed projector satisfying the conclusion. -/
def axisSupport (C P : I → Matrix α α ℂ) : Matrix α α ℂ :=
  supportProjectionMatrix (fun i => axisUpper (C i) (P i)) (fun i => axisLower (C i) (P i))

theorem axisSupport_properties (C P : I → Matrix α α ℂ)
    (h : OrderedFamilies (fun i => (axisUpper (C i) (P i)).toEuclideanLin)
      (fun i => (axisLower (C i) (P i)).toEuclideanLin)) (i : I) :
    axisSupport C P * C i = C i * axisSupport C P ∧
    axisSupport C P * P i = P i ∧ P i * axisSupport C P = P i := by
  have ha := supportProjectionMatrix_commute_a h i
  have hb := supportProjectionMatrix_commute_b h i
  have hp := supportProjectionMatrix_mul_difference h i
  have hp' := difference_mul_supportProjectionMatrix
    (a := fun i => axisUpper (C i) (P i)) (b := fun i => axisLower (C i) (P i)) i
  rw [axis_difference] at hp hp'
  refine ⟨?_,hp,hp'⟩
  rw [← axis_sum (C i) (P i)]
  change _ = _
  dsimp only [axisSupport]
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_one,Matrix.one_mul,ha,hb]

end AmplitudeNorm.CoherentControlRecovery
