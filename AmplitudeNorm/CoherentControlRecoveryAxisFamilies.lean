import AmplitudeNorm.CoherentControlRecoveryAxisGeometry
import AmplitudeNorm.CoherentControlRecoveryAxisSupport

/-! The ordered projection inputs are derived from commuting same-axis
conditional operators, with the diagonalizing frame used only mathematically. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentControl CoherentControlResumeConditional OrderedProjectionRecovery
variable {α I : Type*} [Fintype α] [DecidableEq α]

theorem frame_conditional_blocks (V : Matrix Bool Bool ℂ) (hV : V*V.conjTranspose=1)
    (C P : Matrix α α ℂ) :
    localOutput V * conditionalOperator (axisOfFrame V) C P * localOutput V.conjTranspose =
      unaryBlockDiagonal (C+P) (C-P) := by
  have hr (X : Matrix Bool Bool ℂ) (B : Matrix α α ℂ) :
      localOutput V * Matrix.kronecker X B * localOutput V.conjTranspose =
        Matrix.kronecker (V*X*V.conjTranspose) B := by
    simpa only [Matrix.conjTranspose_conjTranspose] using local_conjugate_kronecker V.conjTranspose X B
  have haxis : V*axisOfFrame V*V.conjTranspose=outputZ := by
    unfold axisOfFrame
    simp only [← Matrix.mul_assoc,hV,Matrix.one_mul]
    rw [Matrix.mul_assoc,hV,Matrix.mul_one]
  rw [conditionalOperator,Matrix.mul_add,Matrix.add_mul,hr,hr,Matrix.mul_one,hV,haxis]
  ext ⟨a,s⟩ ⟨b,t⟩
  cases a <;> cases b <;>
    simp [unaryBlockDiagonal,outputZ,Matrix.kronecker,Matrix.kroneckerMap_apply] <;> ring

theorem unaryBlockDiagonal_commute_blocks (A B C D : Matrix α α ℂ)
    (hc : unaryBlockDiagonal A B * unaryBlockDiagonal C D =
      unaryBlockDiagonal C D * unaryBlockDiagonal A B) : A*C=C*A ∧ B*D=D*B := by
  constructor
  · ext s t
    have h := congrArg (fun M : BipartiteMatrix α => M (false,s) (false,t)) hc
    simpa [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,unaryBlockDiagonal] using h
  · ext s t
    have h := congrArg (fun M : BipartiteMatrix α => M (true,s) (true,t)) hc
    simpa [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,unaryBlockDiagonal] using h

theorem same_axis_blocks_commute (V : Matrix Bool Bool ℂ) (hV : V*V.conjTranspose=1)
    (C P D Q : Matrix α α ℂ)
    (hc : conditionalOperator (axisOfFrame V) C P * conditionalOperator (axisOfFrame V) D Q =
      conditionalOperator (axisOfFrame V) D Q * conditionalOperator (axisOfFrame V) C P) :
    (C+P)*(D+Q)=(D+Q)*(C+P) ∧ (C-P)*(D-Q)=(D-Q)*(C-P) := by
  have hV' : V.conjTranspose*V=1 := mul_eq_one_comm.mp hV
  have hl : localOutput (α := α) V.conjTranspose * localOutput V=1 := by
    rw [localOutput_mul,hV',localOutput_one]
  have hm (A B : BipartiteMatrix α) :
      (localOutput V*A*localOutput V.conjTranspose)*(localOutput V*B*localOutput V.conjTranspose) =
        localOutput V*(A*B)*localOutput V.conjTranspose := by
    calc
      _ = localOutput V*(A*(localOutput V.conjTranspose*localOutput V)*B)*localOutput V.conjTranspose := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hl,Matrix.mul_one]
  apply unaryBlockDiagonal_commute_blocks
  rw [← frame_conditional_blocks V hV C P,← frame_conditional_blocks V hV D Q,hm,hm,hc]

/-- A whole same-axis family of actual commuting conditional operators yields
the proved ordered projection family used to build its support projection. -/
theorem same_axis_orderedFamilies (V : Matrix Bool Bool ℂ) (hV : V*V.conjTranspose=1)
    (C P : I → Matrix α α ℂ)
    (hc : ∀ i, (C i).IsHermitian) (hp : ∀ i, (P i).IsHermitian)
    (hcc : ∀ i, C i*C i=1-P i) (hpp : ∀ i, P i*P i=P i)
    (hcp : ∀ i, C i*P i=0) (hpc : ∀ i, P i*C i=0)
    (hcomm : ∀ i j,
      conditionalOperator (axisOfFrame V) (C i) (P i)*conditionalOperator (axisOfFrame V) (C j) (P j)=
      conditionalOperator (axisOfFrame V) (C j) (P j)*conditionalOperator (axisOfFrame V) (C i) (P i)) :
    OrderedFamilies (fun i => (axisUpper (C i) (P i)).toEuclideanLin)
      (fun i => (axisLower (C i) (P i)).toEuclideanLin) := by
  apply conditional_axis_orderedFamilies C P hc hp hcc hpp hcp hpc
  · exact fun i j => (same_axis_blocks_commute V hV _ _ _ _ (hcomm i j)).1
  · exact fun i j => (same_axis_blocks_commute V hV _ _ _ _ (hcomm i j)).2

end AmplitudeNorm.CoherentControlRecovery
