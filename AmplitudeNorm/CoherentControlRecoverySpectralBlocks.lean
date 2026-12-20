import AmplitudeNorm.CoherentControlRecoveryThreeRayBridge
import AmplitudeNorm.CoherentControlResumeConditional

/-! Spectral block reduction from actual transition coefficients. No spectral
cross-block identity is assumed as a replacement for the transition hypothesis. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentControl CoherentControlResumeConditional
open scoped ComplexOrder
variable {α : Type*} [Fintype α] [DecidableEq α]

def computationalZ : BipartiteMatrix α := localMatrixUnit false false - localMatrixUnit true true

theorem computationalZ_apply (a b : Bool) (s t : α) :
    computationalZ (α := α) (a,s) (b,t) =
      if (a,s) = (b,t) then (if a then -1 else 1) else 0 := by
  cases a <;> cases b <;> by_cases h : s = t <;>
    simp [computationalZ,localMatrixUnit,Matrix.single,Matrix.kronecker_apply,Matrix.one_apply,h]

theorem computationalZ_diagonal : computationalZ (α := α) =
    Matrix.diagonal (fun x => if x.1 then -1 else 1) := by
  ext ⟨a,s⟩ ⟨b,t⟩
  simp [computationalZ_apply,Matrix.diagonal_apply]

theorem computationalZ_square : computationalZ (α := α) * computationalZ = 1 := by
  rw [computationalZ_diagonal,Matrix.diagonal_mul_diagonal]
  ext ⟨a,s⟩ ⟨b,t⟩
  cases a <;> simp [Matrix.diagonal_apply,Matrix.one_apply]

theorem computationalZ_hermitian : (computationalZ (α := α)).IsHermitian := by
  exact (show (localMatrixUnit (α := α) false false).IsHermitian from
    localMatrixUnit_adjoint false false).sub
    (show (localMatrixUnit (α := α) true true).IsHermitian from localMatrixUnit_adjoint true true)

/-- A block diagonal operator commutes with the computational involution. -/
theorem inputBlockDiagonal_commute_Z (M : BipartiteMatrix α) (hm : InputBlockDiagonal M) :
    M * computationalZ = computationalZ * M := by
  rw [computationalZ_diagonal]
  ext ⟨a,s⟩ ⟨b,t⟩
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
  cases a <;> cases b <;> simp [hm.1,hm.2]

theorem inputBlockDiagonal_of_commute_Z (M : BipartiteMatrix α)
    (hm : M * computationalZ = computationalZ * M) : InputBlockDiagonal M := by
  rw [computationalZ_diagonal] at hm
  constructor
  · intro s t
    have h := congrArg (fun A : BipartiteMatrix α => A (false,s) (true,t)) hm
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Bool.false_eq_true,↓reduceIte] at h
    linear_combination -h / 2
  · intro s t
    have h := congrArg (fun A : BipartiteMatrix α => A (true,s) (false,t)) hm
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Bool.false_eq_true,↓reduceIte] at h
    linear_combination h / 2

/-- Exact conversion of vanishing transition diagonals to output-sector
preservation of the conjugated input involution. -/
theorem transition_diagonal_zero_spectral_blocks (U : BipartiteMatrix α)
    (hU : U * U.conjTranspose = 1)
    (h0 : ∀ B : Matrix α α ℂ, transitionFamily U B false false = 0)
    (h1 : ∀ B : Matrix α α ℂ, transitionFamily U B true true = 0) :
    InputBlockDiagonal (U * computationalZ * U.conjTranspose) := by
  have hV : U.conjTranspose * U = 1 := mul_eq_one_comm.mp hU
  have hc0 := inputBlockDiagonal_commute_Z _ (transported_diagonal_blockDiagonal U false h0)
  have hc1 := inputBlockDiagonal_commute_Z _ (transported_diagonal_blockDiagonal U true h1)
  have hc : (U.conjTranspose * computationalZ * U) * computationalZ =
      computationalZ * (U.conjTranspose * computationalZ * U) := by
    have he : U.conjTranspose * computationalZ * U =
        transportedUnit U false false - transportedUnit U true true := by
      simp only [computationalZ,transportedUnit,Matrix.mul_sub,Matrix.sub_mul]
    rw [he,Matrix.sub_mul,Matrix.mul_sub,hc0,hc1]
  apply inputBlockDiagonal_of_commute_Z
  have he := congrArg (fun M : BipartiteMatrix α => U * M * U.conjTranspose) hc
  have hs : computationalZ * (U * computationalZ * U.conjTranspose) =
      (U * computationalZ * U.conjTranspose) * computationalZ := by
    simp only [← Matrix.mul_assoc,hU,Matrix.one_mul] at he
    simpa only [Matrix.mul_assoc,hU,Matrix.mul_one] using he
  exact hs.symm

/-- Diagonal output blocks, extracted rather than assumed. -/
def outputBlock (Q : BipartiteMatrix α) (b : Bool) : Matrix α α ℂ :=
  fun s t => Q (b,s) (b,t)

theorem spectral_block_decomposition (Q : BipartiteMatrix α) (hQ : InputBlockDiagonal Q) :
    Q = unaryBlockDiagonal (outputBlock Q false) (outputBlock Q true) := by
  ext ⟨a,s⟩ ⟨b,t⟩
  cases a <;> cases b <;> simp [unaryBlockDiagonal,outputBlock,hQ.1,hQ.2]

theorem outputBlock_hermitian (Q : BipartiteMatrix α) (hQ : Q.IsHermitian) (b : Bool) :
    (outputBlock Q b).IsHermitian := hQ.submatrix (fun s => (b,s))

theorem outputBlock_square (Q : BipartiteMatrix α) (hb : InputBlockDiagonal Q)
    (hs : Q*Q = 1) (b : Bool) : outputBlock Q b * outputBlock Q b = 1 := by
  ext s t
  have h := congrArg (fun M : BipartiteMatrix α => M (b,s) (b,t)) hs
  cases b <;>
    simpa [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,outputBlock,
      hb.1,hb.2,Matrix.one_apply] using h

theorem computational_projectors_sum :
    localMatrixUnit (α := α) false false + localMatrixUnit true true = 1 := by
  ext ⟨a,s⟩ ⟨b,t⟩
  cases a <;> cases b <;> simp [localMatrixUnit,Matrix.single,Matrix.one_apply]

theorem spectral_minus (U : BipartiteMatrix α) (hU : U*U.conjTranspose = 1) :
    1 - U * computationalZ * U.conjTranspose =
      (2 : ℂ) • (U * localMatrixUnit true true * U.conjTranspose) := by
  have hz : 1 - computationalZ (α := α) = (2 : ℂ) • localMatrixUnit true true := by
    rw [← computational_projectors_sum]
    unfold computationalZ
    module
  calc
    _ = U * (1 - computationalZ) * U.conjTranspose := by
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hU]
    _ = _ := by rw [hz,Matrix.mul_smul,Matrix.smul_mul]

theorem spectral_plus (U : BipartiteMatrix α) (hU : U*U.conjTranspose = 1) :
    1 + U * computationalZ * U.conjTranspose =
      (2 : ℂ) • (U * localMatrixUnit false false * U.conjTranspose) := by
  have hz : 1 + computationalZ (α := α) = (2 : ℂ) • localMatrixUnit false false := by
    rw [← computational_projectors_sum]
    unfold computationalZ
    module
  calc
    _ = U * (1 + computationalZ) * U.conjTranspose := by
      rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hU]
    _ = _ := by rw [hz,Matrix.mul_smul,Matrix.smul_mul]

theorem lower_sandwich_zero (M : BipartiteMatrix α)
    (hz : ∀ s t, M (true,s) (false,t) = 0) :
    localMatrixUnit true true * M * localMatrixUnit false false = 0 := by
  ext ⟨a,s⟩ ⟨b,t⟩
  cases a <;> cases b <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,
      localMatrixUnit,Matrix.single,Matrix.one_apply,hz]

/-- The offdiagonal transition coefficient gives the spectral cross-product
identity in the physical output space, by exact unitary transport. -/
theorem transition_offdiagonal_zero_spectral_cross (U : BipartiteMatrix α)
    (hU : U*U.conjTranspose = 1)
    (hz : ∀ B : Matrix α α ℂ, transitionFamily U B true false = 0) :
    (1 - U*computationalZ*U.conjTranspose) * localMatrixUnit false true *
      (1 + U*computationalZ*U.conjTranspose) = 0 := by
  have hs : localMatrixUnit true true * (U.conjTranspose * localMatrixUnit false true * U) *
      localMatrixUnit false false = 0 := by
    apply lower_sandwich_zero
    intro s t
    simpa only [transitionFamily_single,transportedUnit] using hz (Matrix.single t s 1)
  simp only [spectral_minus U hU,spectral_plus U hU,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have he : (U * localMatrixUnit true true * U.conjTranspose) * localMatrixUnit false true *
      (U * localMatrixUnit false false * U.conjTranspose) =
      U * (localMatrixUnit true true * (U.conjTranspose * localMatrixUnit false true * U) *
        localMatrixUnit false false) * U.conjTranspose := by
    simp only [Matrix.mul_assoc]
  rw [he,hs,Matrix.mul_zero,Matrix.zero_mul,smul_zero]

/-- Taking the upper offdiagonal output block gives the actual nested-block
identity used by the positive conditional action lemma. -/
theorem spectral_cross_output_blocks (Q : BipartiteMatrix α)
    (hb : InputBlockDiagonal Q)
    (hc : (1-Q)*localMatrixUnit false true*(1+Q) = 0) :
    (1-outputBlock Q false)*(1+outputBlock Q true) = 0 := by
  ext s t
  have h := congrArg (fun M : BipartiteMatrix α => M (false,s) (true,t)) hc
  simpa [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,
    localMatrixUnit,Matrix.single,Matrix.one_apply,outputBlock,hb.1,hb.2] using h

/-- A transition family contained in the canonical nilpotent line gives
positive conditional local action, deriving all spectral-block hypotheses. -/
theorem canonical_transition_positive_action (U : BipartiteMatrix α)
    (hU : U*U.conjTranspose = 1)
    (h0 : ∀ B : Matrix α α ℂ, transitionFamily U B false false = 0)
    (h1 : ∀ B : Matrix α α ℂ, transitionFamily U B true true = 0)
    (hz : ∀ B : Matrix α α ℂ, transitionFamily U B true false = 0) :
    ∃ C P : Matrix α α ℂ,
      U*computationalZ*U.conjTranspose =
        Matrix.kronecker (1 : Matrix Bool Bool ℂ) C + Matrix.kronecker outputZ P ∧
      C.IsHermitian ∧ IsStarProjection P ∧ P.PosSemidef ∧
      C*P = 0 ∧ P*C = 0 ∧ C*C = 1-P := by
  let Q := U*computationalZ*U.conjTranspose
  have hQ : Q.IsHermitian := by
    change (U*computationalZ*U.conjTranspose).conjTranspose = U*computationalZ*U.conjTranspose
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      computationalZ_hermitian.eq,Matrix.mul_assoc]
  have hQQ : Q*Q = 1 := by
    have hV : U.conjTranspose*U = 1 := mul_eq_one_comm.mp hU
    dsimp only [Q]
    calc
      _ = U * (computationalZ * (U.conjTranspose*U) * computationalZ) * U.conjTranspose := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV,Matrix.mul_one,computationalZ_square,Matrix.mul_one,hU]
  have hb := transition_diagonal_zero_spectral_blocks U hU h0 h1
  obtain ⟨C,P,he,hh⟩ := exists_positive_conditional_local_action
    (outputBlock Q false) (outputBlock Q true)
    (outputBlock_hermitian Q hQ false) (outputBlock_hermitian Q hQ true)
    (outputBlock_square Q hb hQQ false) (outputBlock_square Q hb hQQ true)
    (spectral_cross_output_blocks Q hb (transition_offdiagonal_zero_spectral_cross U hU hz))
  exact ⟨C,P,(spectral_block_decomposition Q hb).trans he,hh⟩

end AmplitudeNorm.CoherentControlRecovery
