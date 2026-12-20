import AmplitudeNorm.CompactUnaryTernaryWitness
import AmplitudeNorm.CompactUnaryTernaryGadget

/-! The two surviving retained minor witnesses certify genuine tripartite
rank, and attaching an actual full-rank pair preserves those witnesses. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open CircuitTensor
variable {K : Type*} [Field K]

def firstFlatten (w : Bool → Bool → Bool → K) : Matrix Bool (Bool × Bool) K :=
  fun a z => w a z.1 z.2

def secondFlatten (w : Bool → Bool → Bool → K) : Matrix Bool (Bool × Bool) K :=
  fun b z => w z.1 b z.2

def thirdFlatten (w : Bool → Bool → Bool → K) : Matrix Bool (Bool × Bool) K :=
  fun c z => w z.1 z.2 c

def firstThirdMatrix (w : Bool → Bool → Bool → K) (d : K × K) : Matrix Bool Bool K :=
  fun a c => w a false c * d.1 + w a true c * d.2

def secondThirdMatrix (w : Bool → Bool → Bool → K) (d : K × K) : Matrix Bool Bool K :=
  fun b c => w false b c * d.1 + w true b c * d.2

theorem bool_det (M : Matrix Bool Bool K) :
    M.det = M false false * M true true - M false true * M true false := by
  rw [← Matrix.det_submatrix_equiv_self finTwoEquiv M, Matrix.det_fin_two]
  rfl

theorem det_firstThirdMatrix (w : Bool → Bool → Bool → K) (d : K × K) :
    (firstThirdMatrix w d).det = firstThirdMinor w d := by rw [bool_det]; rfl

theorem det_secondThirdMatrix (w : Bool → Bool → Bool → K) (d : K × K) :
    (secondThirdMatrix w d).det = secondThirdMinor w d := by rw [bool_det]; rfl

def pairProjection (d : K × K) : Matrix (Bool × Bool) Bool K :=
  fun z c => if z.2 = c then (if z.1 then d.2 else d.1) else 0

def pairProjectionRight (d : K × K) : Matrix (Bool × Bool) Bool K :=
  fun z a => if z.1 = a then (if z.2 then d.2 else d.1) else 0

theorem firstFlatten_projection (w : Bool → Bool → Bool → K) (d : K × K) :
    firstFlatten w * pairProjection d = firstThirdMatrix w d := by
  ext a c
  cases c <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      firstFlatten, pairProjection, firstThirdMatrix, add_comm]

theorem secondFlatten_projection (w : Bool → Bool → Bool → K) (d : K × K) :
    secondFlatten w * pairProjection d = secondThirdMatrix w d := by
  ext b c
  cases c <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      secondFlatten, pairProjection, secondThirdMatrix, add_comm]

theorem thirdFlatten_projection (w : Bool → Bool → Bool → K) (d : K × K) :
    thirdFlatten w * pairProjectionRight d = (firstThirdMatrix w d).transpose := by
  ext c a
  cases a <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      thirdFlatten, pairProjectionRight, firstThirdMatrix, add_comm]

/-- A full-rank binary contraction certifies full row rank of its parent. -/
theorem rank_two_of_projection {ι : Type*} [Fintype ι]
    (M : Matrix Bool ι K) (P : Matrix ι Bool K) (h : (M * P).det ≠ 0) : M.rank = 2 := by
  apply Nat.le_antisymm
  · simpa using Matrix.rank_le_card_height M
  · have hr := Matrix.rank_mul_le_left M P
    rw [Matrix.rank_of_det_ne_zero h] at hr
    simpa using hr

/-- Two connected retained minors cover all three one-port flattenings. -/
theorem three_ranks_of_minor_witnesses (w : Bool → Bool → Bool → K) (d e : K × K)
    (hd : firstThirdMinor w d ≠ 0) (he : secondThirdMinor w e ≠ 0) :
    (firstFlatten w).rank = 2 ∧ (secondFlatten w).rank = 2 ∧ (thirdFlatten w).rank = 2 := by
  refine ⟨rank_two_of_projection _ (pairProjection d) ?_,
    rank_two_of_projection _ (pairProjection e) ?_,
    rank_two_of_projection _ (pairProjectionRight d) ?_⟩
  · rwa [firstFlatten_projection, det_firstThirdMatrix]
  · rwa [secondFlatten_projection, det_secondThirdMatrix]
  · rwa [thirdFlatten_projection, Matrix.det_transpose, det_firstThirdMatrix]

/-- The coefficient action of attaching a pair at the third retained index. -/
def attachCoefficients (w : Bool → Bool → Bool → K) (B : Matrix Bool Bool K) :
    Bool → Bool → Bool → K := fun a b c => ∑ k, w a b k * B k c

theorem firstThirdMatrix_attach (w : Bool → Bool → Bool → K) (B : Matrix Bool Bool K)
    (d : K × K) : firstThirdMatrix (attachCoefficients w B) d = firstThirdMatrix w d * B := by
  ext a c
  simp only [firstThirdMatrix, attachCoefficients, Matrix.mul_apply, Fintype.sum_bool]
  ring

theorem secondThirdMatrix_attach (w : Bool → Bool → Bool → K) (B : Matrix Bool Bool K)
    (d : K × K) : secondThirdMatrix (attachCoefficients w B) d = secondThirdMatrix w d * B := by
  ext a c
  simp only [secondThirdMatrix, attachCoefficients, Matrix.mul_apply, Fintype.sum_bool]
  ring

theorem firstThirdMinor_attach (w : Bool → Bool → Bool → K) (B : Matrix Bool Bool K)
    (d : K × K) : firstThirdMinor (attachCoefficients w B) d = firstThirdMinor w d * B.det := by
  rw [← det_firstThirdMatrix, firstThirdMatrix_attach, Matrix.det_mul, det_firstThirdMatrix]

theorem secondThirdMinor_attach (w : Bool → Bool → Bool → K) (B : Matrix Bool Bool K)
    (d : K × K) : secondThirdMinor (attachCoefficients w B) d = secondThirdMinor w d * B.det := by
  rw [← det_secondThirdMatrix, secondThirdMatrix_attach, Matrix.det_mul, det_secondThirdMatrix]

def gadgetTernaryCoefficients {G : Library} (T : Gadget G 1 2) : Bool → Bool → Bool → ℂ :=
  fun a b c => T.matrix (retainedBits a b ∘ finTwoEquiv) (fun _ => c)

def pairCoefficients {G : Library} (B : Gadget G 0 2) : Matrix Bool Bool ℂ :=
  fun a b => B.matrix (join (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)) Fin.elim0

def stateTernaryCoefficients {G : Library} (S : Gadget G 0 3) : Bool → Bool → Bool → ℂ :=
  fun a b c => S.matrix (join (retainedBits a b ∘ finTwoEquiv) (fun _ : Fin 1 => c)) Fin.elim0

theorem pairCoefficients_det {G : Library} (B : Gadget G 0 2) :
    (pairCoefficients B).det = (marginalFlatten (fun y => B.matrix y Fin.elim0)).det := by
  rw [bool_det, unary_det]
  unfold pairCoefficients marginalFlatten
  ring

theorem actual_attachCoefficients {G : Library} (T : Gadget G 1 2) (B : Gadget G 0 2) :
    stateTernaryCoefficients (attachPair T B) = attachCoefficients (gadgetTernaryCoefficients T)
      (pairCoefficients B) := by
  funext a b c
  rw [stateTernaryCoefficients, attachPair_matrix, unary_sum]
  simp only [attachCoefficients, gadgetTernaryCoefficients, pairCoefficients, Fintype.sum_bool]
  ring

/-- Actual attachment of an actual full-rank pair produces an actual state
whose three one-port flattenings all have rank two. -/
theorem actual_attach_three_ranks {G : Library} (T : Gadget G 1 2) (B : Gadget G 0 2)
    (d e : ℂ × ℂ)
    (hd : firstThirdMinor (gadgetTernaryCoefficients T) d ≠ 0)
    (he : secondThirdMinor (gadgetTernaryCoefficients T) e ≠ 0)
    (hB : (marginalFlatten (fun y => B.matrix y Fin.elim0)).det ≠ 0) :
    (firstFlatten (stateTernaryCoefficients (attachPair T B))).rank = 2 ∧
    (secondFlatten (stateTernaryCoefficients (attachPair T B))).rank = 2 ∧
    (thirdFlatten (stateTernaryCoefficients (attachPair T B))).rank = 2 := by
  rw [actual_attachCoefficients]
  apply three_ranks_of_minor_witnesses _ d e
  · rw [firstThirdMinor_attach, pairCoefficients_det]
    exact mul_ne_zero hd hB
  · rw [secondThirdMinor_attach, pairCoefficients_det]
    exact mul_ne_zero he hB

end AmplitudeNorm.CompactUnary
