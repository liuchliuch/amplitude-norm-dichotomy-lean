import AmplitudeNorm.CompactResumeStabilizerLogical

/-! A concrete index-two extension of a finite signed Pauli stabilizer group.
The carrier is an explicit union of two cosets. A common nonzero fixed vector
excludes minus identity, so no unstated stabilizer-rank theorem is required. -/
noncomputable section
namespace AmplitudeNorm.CompactStabilizer
open PauliCentralizer PauliAlgebra CliffordStabilizers
variable {n : ℕ}
namespace SignedGroup

/-- Adjoin a commuting Hermitian Pauli. All consistency conditions are proved
using the common fixed vector, rather than assumed as a group certificate. -/
def adjoin (S : SignedGroup n) (P : QMatrix n)
    (hp : IsPauli P) (hh : P.conjTranspose = P)
    (hc : ∀ R ∈ S.carrier, P*R = R*P)
    (v : Bits n → ℂ) (hv : v ≠ 0)
    (hS : ∀ R ∈ S.carrier, R.mulVec v = v) (hP : P.mulVec v = v) : SignedGroup n where
  carrier := S.carrier ∪ S.carrier.image (P * ·)
  one_mem := Finset.mem_union_left _ S.one_mem
  mul_mem := by
    classical
    intro A hA B hB
    rcases Finset.mem_union.mp hA with hA | hA <;>
      rcases Finset.mem_union.mp hB with hB | hB
    · exact Finset.mem_union_left _ (S.mul_mem A hA B hB)
    · obtain ⟨B, hBB, rfl⟩ := Finset.mem_image.mp hB
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨A*B, S.mul_mem A hA B hBB, ?_⟩
      rw [← Matrix.mul_assoc, hc A hA, Matrix.mul_assoc]
    · obtain ⟨A, hAA, rfl⟩ := Finset.mem_image.mp hA
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨A*B, S.mul_mem A hAA B hB, ?_⟩
      exact (Matrix.mul_assoc _ _ _).symm
    · obtain ⟨A, hAA, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨B, hBB, rfl⟩ := Finset.mem_image.mp hB
      have he : (P*A)*(P*B) = A*B := by
        calc
          _ = (P*(A*P))*B := by simp only [Matrix.mul_assoc]
          _ = (P*(P*A))*B := by rw [← hc A hAA]
          _ = A*B := by rw [← Matrix.mul_assoc P P A, hermitian_square hp hh, Matrix.one_mul]
      rw [he]
      exact Finset.mem_union_left _ (S.mul_mem A hAA B hBB)
  pauli := by
    intro R hR
    rcases Finset.mem_union.mp hR with hR | hR
    · exact S.pauli R hR
    · obtain ⟨R, hRR, rfl⟩ := Finset.mem_image.mp hR
      exact mul_isPauli hp (S.pauli R hRR)
  hermitian := by
    intro R hR
    rcases Finset.mem_union.mp hR with hR | hR
    · exact S.hermitian R hR
    · obtain ⟨R, hRR, rfl⟩ := Finset.mem_image.mp hR
      rw [Matrix.conjTranspose_mul, hh, S.hermitian R hRR, ← hc R hRR]
  minus_one_not_mem := by
    classical
    intro h
    have hfix : (-(1 : QMatrix n)).mulVec v = v := by
      rcases Finset.mem_union.mp h with h | h
      · exact hS _ h
      · obtain ⟨R, hR, he⟩ := Finset.mem_image.mp h
        rw [← he, ← Matrix.mulVec_mulVec, hS R hR, hP]
    apply hv
    ext i
    have hi := congrFun hfix i
    simp only [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply] at hi
    change v i = 0
    linear_combination -hi / 2

theorem adjoin_fixes (S : SignedGroup n) (P : QMatrix n)
    (hp : IsPauli P) (hh : P.conjTranspose = P)
    (hc : ∀ R ∈ S.carrier, P*R = R*P)
    (v : Bits n → ℂ) (hv : v ≠ 0)
    (hS : ∀ R ∈ S.carrier, R.mulVec v = v) (hP : P.mulVec v = v) :
    ∀ R ∈ (S.adjoin P hp hh hc v hv hS hP).carrier, R.mulVec v = v := by
  intro R hR
  rcases Finset.mem_union.mp hR with hR | hR
  · exact hS R hR
  · obtain ⟨R, hRR, rfl⟩ := Finset.mem_image.mp hR
    rw [← Matrix.mulVec_mulVec, hS R hRR, hP]

theorem adjoin_card (S : SignedGroup n) (P : QMatrix n)
    (hp : IsPauli P) (hh : P.conjTranspose = P)
    (hc : ∀ R ∈ S.carrier, P*R = R*P)
    (v : Bits n → ℂ) (hv : v ≠ 0)
    (hS : ∀ R ∈ S.carrier, R.mulVec v = v) (hP : P.mulVec v = v)
    (hout : P ∉ S.carrier) :
    (S.adjoin P hp hh hc v hv hS hP).carrier.card = 2 * S.carrier.card := by
  classical
  have hd : Disjoint S.carrier (S.carrier.image (P * ·)) := by
    apply Finset.disjoint_left.mpr
    intro Q hQ hQ'
    obtain ⟨R, hR, he⟩ := Finset.mem_image.mp hQ'
    have he' := congrArg (· * R) he
    rw [Matrix.mul_assoc, S.square hR, Matrix.mul_one] at he'
    exact hout (he' ▸ S.mul_mem Q hQ R hR)
  have hi : Function.Injective (P * · : QMatrix n → QMatrix n) := by
    intro A B h
    have he := congrArg (P * ·) h
    simpa only [← Matrix.mul_assoc, hermitian_square hp hh, Matrix.one_mul] using he
  change (S.carrier ∪ S.carrier.image (P * ·)).card = _
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hi]
  omega

end SignedGroup
end AmplitudeNorm.CompactStabilizer
