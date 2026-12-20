import AmplitudeNorm.CoherentControlRecoveryPhysicalFamilies

/-! Both unary eigenrays of every nonzero constructed class sector have
nonzero commuting spectral projections. This prepares an actual paired-column
argument without assuming the availability of a coordinate unitary. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentControl CoherentControlResumeConditional

def axisProjector (V : Matrix Bool Bool ℂ) (b : Bool) : Matrix Bool Bool ℂ :=
  V.conjTranspose*Matrix.single b b 1*V

theorem axisProjector_apply (V : Matrix Bool Bool ℂ) (b a c : Bool) :
    axisProjector V b a c=V.conjTranspose a b*V b c := by
  cases b <;> simp [axisProjector,Matrix.mul_apply,Matrix.single,Matrix.conjTranspose_apply]

theorem axisProjector_hermitian (V : Matrix Bool Bool ℂ) (b : Bool) :
    (axisProjector V b).IsHermitian := by
  ext a c
  simp [axisProjector_apply,Matrix.conjTranspose_apply,mul_comm]

theorem axisProjector_square (V : Matrix Bool Bool ℂ) (hV : V*V.conjTranspose=1) (b : Bool) :
    axisProjector V b*axisProjector V b=axisProjector V b := by
  have he : (Matrix.single b b (1 : ℂ))*(Matrix.single b b 1)=Matrix.single b b 1 := by
    ext a c
    cases a <;> cases b <;> cases c <;> simp [Matrix.mul_apply,Matrix.single]
  unfold axisProjector
  calc
    _ = V.conjTranspose*(Matrix.single b b 1*(V*V.conjTranspose)*Matrix.single b b 1)*V := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hV,Matrix.mul_one,he]

theorem axisProjector_nonzero (V : Matrix Bool Bool ℂ) (hV : V*V.conjTranspose=1) (b : Bool) :
    axisProjector V b ≠ 0 := by
  intro hz
  have he : V*axisProjector V b*V.conjTranspose=Matrix.single b b 1 := by
    unfold axisProjector
    simp only [← Matrix.mul_assoc,hV,Matrix.one_mul]
    rw [Matrix.mul_assoc,hV,Matrix.mul_one]
  rw [hz,Matrix.mul_zero,Matrix.zero_mul] at he
  have h := congrArg (fun M : Matrix Bool Bool ℂ => M b b) he
  simpa [Matrix.single] using h

theorem axisProjector_sum (V : Matrix Bool Bool ℂ) (hV : V*V.conjTranspose=1) :
    axisProjector V false+axisProjector V true=1 := by
  have hV' : V.conjTranspose*V=1 := mul_eq_one_comm.mp hV
  have he : Matrix.single false false (1 : ℂ)+Matrix.single true true 1=(1 : Matrix Bool Bool ℂ) := by
    ext a b
    cases a <;> cases b <;> simp [Matrix.single]
  simp only [axisProjector,← Matrix.add_mul,← Matrix.mul_add,he,Matrix.mul_one,hV']

theorem axisProjector_axis_difference (V : Matrix Bool Bool ℂ) :
    axisProjector V false-axisProjector V true=axisOfFrame V := by
  have he : Matrix.single false false (1 : ℂ)-Matrix.single true true 1=outputZ := by
    ext a b
    cases a <;> cases b <;> simp [Matrix.single,outputZ]
  simp only [axisProjector,← Matrix.sub_mul,← Matrix.mul_sub,he,axisOfFrame]

theorem axisProjector_formula (V : Matrix Bool Bool ℂ) (hV : V*V.conjTranspose=1) (b : Bool) :
    axisProjector V b=(1/2 : ℂ) • (1+(if b then -axisOfFrame V else axisOfFrame V)) := by
  have hs := axisProjector_sum V hV
  have hd := axisProjector_axis_difference V
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte]
    rw [← hs,← hd]
    module
  · simp only [↓reduceIte]
    rw [← hs,← hd]
    module

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A vector fixed by the unary spectral projector has the specified unary
axis column as its first tensor factor, including its exact scalar. -/
theorem axisProjector_fixed_product (V : Matrix Bool Bool ℂ) (b : Bool)
    (v : Bool × α → ℂ) (hv : (localOutput (axisProjector V b)).mulVec v=v) :
    ∃ w : α → ℂ, ∀ a s, v (a,s)=V.conjTranspose a b*w s := by
  refine ⟨fun s => ∑ c : Bool, V b c*v (c,s),?_⟩
  intro a s
  have he := congrFun hv (a,s)
  rw [localOutput_mulVec] at he
  rw [← he]
  simp only [axisProjector_apply,Finset.mul_sum,mul_assoc]

namespace ConditionalFamily
variable {I : Type*} [Fintype I] (F : ConditionalFamily I α)

def sectorRay (q : F.AxisClass) (b : Bool) : BipartiteMatrix α :=
  Matrix.kronecker (axisProjector (F.frame (F.representative q)) b) (F.classSupport q)

theorem sectorRay_square (q : F.AxisClass) (b : Bool) :
    F.sectorRay q b*F.sectorRay q b=F.sectorRay q b := by
  simp only [sectorRay,kronecker_product,axisProjector_square _ (F.unitary _),F.classSupport_square]

theorem sectorRay_nonzero (q : F.AxisClass) (b : Bool) (hs : F.classSupport q ≠ 0) :
    F.sectorRay q b ≠ 0 := by
  intro hz
  exact hs (kronecker_right_zero_of_left_nonzero _ _
    (axisProjector_nonzero _ (F.unitary _) b) hz)

theorem sectorRay_formula (q : F.AxisClass) (b : Bool) :
    F.sectorRay q b=(1/2 : ℂ) •
      (Matrix.kronecker (1 : Matrix Bool Bool ℂ) (F.classSupport q)+
        (if b then -(Matrix.kronecker (F.axis (F.representative q)) (F.classSupport q))
          else Matrix.kronecker (F.axis (F.representative q)) (F.classSupport q))) := by
  rw [sectorRay,axisProjector_formula _ (F.unitary _)]
  cases b <;> ext ⟨a,s⟩ ⟨c,t⟩ <;>
    simp [Matrix.kronecker,Matrix.kroneckerMap_apply,smul_eq_mul,add_mul] <;> ring

theorem sectorRay_commute (q : F.AxisClass) (b : Bool) (i : I) :
    F.sectorRay q b*F.operator i=F.operator i*F.sectorRay q b := by
  rw [F.sectorRay_formula]
  cases b <;>
    simp only [Bool.false_eq_true,↓reduceIte,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
      Matrix.neg_mul,Matrix.mul_neg,F.lifted_classSupport_commute,F.class_axis_commute]

theorem sectorRay_pair_sum (q : F.AxisClass) :
    F.sectorRay q false+F.sectorRay q true=Matrix.kronecker (1 : Matrix Bool Bool ℂ) (F.classSupport q) := by
  rw [F.sectorRay_formula q false,F.sectorRay_formula q true]
  simp only [Bool.false_eq_true,↓reduceIte]
  module

theorem sectorRay_fixed_product (q : F.AxisClass) (b : Bool) (v : Bool × α → ℂ)
    (hv : (F.sectorRay q b).mulVec v=v) :
    ∃ w : α → ℂ, ∀ a s, v (a,s)=(F.frame (F.representative q)).conjTranspose a b*w s := by
  apply axisProjector_fixed_product
  have he : localOutput (axisProjector (F.frame (F.representative q)) b)*F.sectorRay q b=F.sectorRay q b := by
    simp only [localOutput,sectorRay,kronecker_product,axisProjector_square _ (F.unitary _),Matrix.one_mul]
  calc
    _ = (localOutput (axisProjector (F.frame (F.representative q)) b)).mulVec ((F.sectorRay q b).mulVec v) := by rw [hv]
    _ = v := by rw [Matrix.mulVec_mulVec,he,hv]

end ConditionalFamily
end AmplitudeNorm.CoherentControlRecovery
