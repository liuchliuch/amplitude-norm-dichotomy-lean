import AmplitudeNorm.CompactAxisPencil
import Mathlib.Analysis.Complex.Basic

/-! The exact nonharmonic certificate for two orthogonal bases in their
standard unitary chart. Vectors need not be normalized because the test is
projective. The parameters `t > 0` and `t ≠ 1` mean distinct non-MUB bases. -/
noncomputable section
namespace AmplitudeNorm.CompactAxis
open ProjectiveGrid

/-- Two orthogonal pairs `[1:0],[0:1]` and `[1:t],[t:-1]`. -/
def orthogonalFourRays (t : ℝ) : Fin 4 → ℂ × ℂ :=
  ![(1,0),(0,1),(1,t),(t,-1)]

theorem orthogonalFourRays_distinct (t : ℝ) (ht : 0 < t) :
    ∀ i j, i ≠ j → DistinctRays (orthogonalFourRays t i) (orthogonalFourRays t j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [orthogonalFourRays, DistinctRays]
  all_goals norm_cast
  all_goals norm_num at *
  all_goals nlinarith [sq_nonneg t]

/-- The six projective cross-ratios of two distinct orthogonal bases are
nonharmonic unless the bases are mutually unbiased (`t = 1`). -/
theorem orthogonalFourRays_nonharmonic (t : ℝ) (ht : 0 < t) (ht1 : t ≠ 1) :
    ¬ ProjectivelyHarmonic (orthogonalFourRays t) := by
  have htsq : t * t ≠ 1 := by
    intro he
    have hf : (t-1)*(t+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hf with h | h
    · exact ht1 (by linarith)
    · linarith
  rintro ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,M,hM,hi,hj,hk,hl⟩
  have hh := bracket_relation_of_coordinateMap M hM
    (orthogonalFourRays t i) (orthogonalFourRays t j)
    (orthogonalFourRays t k) (orthogonalFourRays t l) hi hj hk hl
  clear hi hj hk hl hM M
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp_all [orthogonalFourRays, bracket]
  all_goals norm_cast at hh
  all_goals norm_num at hh
  all_goals first | nlinarith [sq_nonneg t] | exact htsq (by nlinarith)

/-- Arbitrary complex amplitudes and their Hermitian-orthogonal complement.
This avoids assuming that the second basis has already had its phase removed. -/
def orthogonalPairFourRays (a b : ℂ) : Fin 4 → ℂ × ℂ :=
  ![(1,0),(0,1),(a,b),(-star b,star a)]

theorem orthogonalPairFourRays_nonzero (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∀ i, NonzeroRay (orthogonalPairFourRays a b i) := by
  intro i
  fin_cases i <;> simp [orthogonalPairFourRays,NonzeroRay,ha,hb]

theorem orthogonalPairFourRays_distinct (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∀ i j, i ≠ j → DistinctRays (orthogonalPairFourRays a b i) (orthogonalPairFourRays a b j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [orthogonalPairFourRays,DistinctRays]
  all_goals intro he
  all_goals first | exact ha he.symm | exact hb he.symm | exact (star_ne_zero.mpr ha) he.symm | skip
  all_goals try simp only [Complex.mul_conj',Complex.conj_mul'] at he
  all_goals norm_cast at he
  all_goals nlinarith [sq_pos_of_pos (norm_pos_iff.mpr ha), sq_pos_of_pos (norm_pos_iff.mpr hb)]

theorem orthogonalPairFourRays_nonharmonic (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ‖a‖ ^ 2 ≠ ‖b‖ ^ 2) : ¬ ProjectivelyHarmonic (orthogonalPairFourRays a b) := by
  have hapos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hbpos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
  rintro ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,M,hM,hi,hj,hk,hl⟩
  have hh := bracket_relation_of_coordinateMap M hM
    (orthogonalPairFourRays a b i) (orthogonalPairFourRays a b j)
    (orthogonalPairFourRays a b k) (orthogonalPairFourRays a b l) hi hj hk hl
  clear hi hj hk hl hM M
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    try contradiction
  all_goals norm_num [orthogonalPairFourRays, bracket, mul_neg, neg_mul] at hh
  all_goals simp only [Complex.mul_conj', Complex.conj_mul'] at hh
  all_goals norm_cast at hh
  all_goals first | nlinarith | exact hab (by linarith)

end AmplitudeNorm.CompactAxis
