import AmplitudeNorm.CoherentControlRecoveryAxisClasses
import AmplitudeNorm.CoherentControlRecoveryZeroSector

/-! The finite axis supports sum to the identity. Every sector is constructed
from the actual projection ranges; the residual sector is proved zero. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentControl
namespace ConditionalFamily
variable {α I : Type*} [Fintype α] [DecidableEq α] [Fintype I]
variable (F : ConditionalFamily I α)

def totalSupport : Matrix α α ℂ := ∑ q : F.AxisClass, F.classSupport q

theorem totalSupport_mul_class (q : F.AxisClass) :
    F.totalSupport*F.classSupport q=F.classSupport q := by
  classical
  rw [totalSupport,Matrix.sum_mul]
  rw [Finset.sum_eq_single q]
  · exact F.classSupport_square q
  · intro r _ hrq
    exact (F.classSupport_orthogonal r q hrq).1
  · intro h
    exact (h (Finset.mem_univ q)).elim

theorem totalSupport_square : F.totalSupport*F.totalSupport=F.totalSupport := by
  conv_lhs => rhs; rw [totalSupport]
  rw [Matrix.mul_sum]
  simp only [F.totalSupport_mul_class]
  rfl

theorem totalSupport_commute_common (i : I) :
    F.totalSupport*F.common i=F.common i*F.totalSupport := by
  simp only [totalSupport,Matrix.sum_mul,Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun q _ => (F.classSupport_commute_all q i).1)

theorem totalSupport_commute_projection (i : I) :
    F.totalSupport*F.projection i=F.projection i*F.totalSupport := by
  simp only [totalSupport,Matrix.sum_mul,Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun q _ => (F.classSupport_commute_all q i).2)

theorem totalSupport_mul_projection (i : I) : F.totalSupport*F.projection i=F.projection i := by
  classical
  simp only [totalSupport,Matrix.sum_mul,F.classSupport_mul_projection]
  simp

/-- Completeness of the axis sectors follows from simple-spectrum commutant
rigidity and the exact conditional support identities. -/
theorem totalSupport_eq_one
    (hsimple : ∀ A B : BipartiteMatrix α,
      (∀ i, A*F.operator i=F.operator i*A) →
      (∀ i, B*F.operator i=F.operator i*B) → A*B=B*A) : F.totalSupport=1 := by
  have hs : (1-F.totalSupport)*(1-F.totalSupport)=1-F.totalSupport := by
    calc
      _ = 1-F.totalSupport-F.totalSupport+F.totalSupport*F.totalSupport := by noncomm_ring
      _ = _ := by rw [F.totalSupport_square]; abel
  have hc (i : I) : (1-F.totalSupport)*F.common i=F.common i*(1-F.totalSupport) := by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,F.totalSupport_commute_common]
  have hp (i : I) : (1-F.totalSupport)*F.projection i=0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,F.totalSupport_mul_projection,sub_self]
  have hp' (i : I) : F.projection i*(1-F.totalSupport)=0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← F.totalSupport_commute_projection,F.totalSupport_mul_projection,sub_self]
  have hz := zero_axis_sector_vanishes F.axis F.common F.projection hsimple
    (1-F.totalSupport) hs hc hp hp'
  exact (sub_eq_zero.mp hz).symm

/-- Each lifted class support commutes with every full conditional operator. -/
theorem lifted_classSupport_commute (q : F.AxisClass) (i : I) :
    Matrix.kronecker (1 : Matrix Bool Bool ℂ) (F.classSupport q)*F.operator i=
      F.operator i*Matrix.kronecker (1 : Matrix Bool Bool ℂ) (F.classSupport q) := by
  have hc := F.classSupport_commute_all q i
  simp only [operator,conditionalOperator,Matrix.mul_add,Matrix.add_mul,kronecker_product,
    Matrix.one_mul,Matrix.mul_one,hc.1,hc.2]

/-- On its own sector the chosen unary class axis commutes with every
conditional action. Outside the class both projection products vanish. -/
theorem class_axis_commute (q : F.AxisClass) (i : I) :
    Matrix.kronecker (F.axis (F.representative q)) (F.classSupport q)*F.operator i=
      F.operator i*Matrix.kronecker (F.axis (F.representative q)) (F.classSupport q) := by
  have hcomm := F.classSupport_commute_all q i
  let r : F.AxisClass := Quotient.mk F.axisSetoid i
  let ii : F.Fiber r := ⟨i,rfl⟩
  by_cases hqr : q=r
  · subst q
    have haxis : F.axis (F.representative r)*F.axis i=F.axis i*F.axis (F.representative r) := by
      have he := F.axis_signed r ii
      change F.axis i=F.sign r ii • F.axis (F.representative r) at he
      rw [he,Matrix.mul_smul,Matrix.smul_mul]
    simp only [operator,conditionalOperator,Matrix.mul_add,Matrix.add_mul,kronecker_product,
      Matrix.one_mul,Matrix.mul_one,hcomm.1,hcomm.2,haxis]
  · have hz : F.classSupport q*F.projection i=0 := by
      simpa only [classSupport_mul_projection,show q ≠ Quotient.mk F.axisSetoid i from hqr,↓reduceIte]
    have hz' : F.projection i*F.classSupport q=0 := hcomm.2.symm.trans hz
    simp only [operator,conditionalOperator,Matrix.mul_add,Matrix.add_mul,kronecker_product,
      Matrix.one_mul,Matrix.mul_one,hcomm.1,hz,hz']
    simp

end ConditionalFamily
end AmplitudeNorm.CoherentControlRecovery
