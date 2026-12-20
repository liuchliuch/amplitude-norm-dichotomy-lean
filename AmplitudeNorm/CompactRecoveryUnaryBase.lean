import AmplitudeNorm.CompactRecoveryMixedInduction

/-! Zero-wire and unary base cases in the literal signed-Pauli definition.
No Clifford orbit characterization is assumed. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer PauliCentralizer PauliAlgebra PauliGeneratorClosure
variable {n : ℕ}

def trivialSignedGroup (n : ℕ) : SignedGroup n where
  carrier := {1}
  one_mem := Finset.mem_singleton_self _
  mul_mem := by
    intro P hP Q hQ
    simp only [Finset.mem_singleton] at *
    rw [hP, hQ, Matrix.one_mul]
  pauli := by
    intro P hP
    rw [Finset.mem_singleton.mp hP]
    exact one_isPauli
  hermitian := by
    intro P hP
    rw [Finset.mem_singleton.mp hP, Matrix.conjTranspose_one]
  minus_one_not_mem := by
    intro h
    have he := congrArg (fun M : QMatrix n => M (fun _ => false) (fun _ => false))
      (Finset.mem_singleton.mp h)
    norm_num at he

theorem trivialSignedGroup_fixes (v : Bits n → ℂ) :
    ∀ P ∈ (trivialSignedGroup n).carrier, P.mulVec v = v := by
  intro P hP
  have hp : P = 1 := Finset.mem_singleton.mp hP
  rw [hp, Matrix.one_mulVec]

theorem zero_wire_stabilizer (v : Bits 0 → ℂ) (hv : IsNormalized v) :
    IsStabilizerState v :=
  ⟨hv, trivialSignedGroup 0, by simp [trivialSignedGroup], trivialSignedGroup_fixes v⟩

/-- Every normalized eigenvector of a nonidentity Hermitian one-qubit Pauli
has an explicit maximal signed stabilizer group of size two. -/
theorem unary_stabilizer_of_pauli (v : Bits 1 → ℂ) (hv : IsNormalized v)
    (P : QMatrix 1) (hp : IsPauli P) (hh : P.conjTranspose = P)
    (hne : P ≠ 1) (hfix : P.mulVec v = v) : IsStabilizerState v := by
  let S := trivialSignedGroup 1
  have hc : ∀ Q ∈ S.carrier, P*Q = Q*P := by
    intro Q hQ
    have hq : Q = 1 := Finset.mem_singleton.mp hQ
    rw [hq, Matrix.mul_one, Matrix.one_mul]
  have hout : P ∉ S.carrier := by
    intro h
    exact hne (Finset.mem_singleton.mp h)
  have hv0 := normalized_ne_zero hv
  let T := S.adjoin P hp hh hc v hv0 (trivialSignedGroup_fixes v) hfix
  refine ⟨hv, T, ?_, S.adjoin_fixes _ _ _ _ _ _ _ _⟩
  have ht := S.adjoin_card P hp hh hc v hv0 (trivialSignedGroup_fixes v) hfix hout
  simpa only [show T = S.adjoin P hp hh hc v hv0 (trivialSignedGroup_fixes v) hfix from rfl,
    show S.carrier.card = 1 from Finset.card_singleton _, pow_one, mul_one] using ht

/-- The unary stabilizer condition is exactly a literal Pauli-axis
condition, making the octahedral base-case obligation explicit. -/
theorem unary_stabilizer_iff (v : Bits 1 → ℂ) :
    IsStabilizerState v ↔ IsNormalized v ∧ ∃ P : QMatrix 1,
      IsPauli P ∧ P.conjTranspose = P ∧ P ≠ 1 ∧ P.mulVec v = v := by
  constructor
  · rintro ⟨hv, S, hS, hfix⟩
    have hc : 1 < S.carrier.card := by rw [hS]; norm_num
    obtain ⟨P, hP, hp⟩ := Finset.exists_mem_ne hc 1
    exact ⟨hv, P, S.pauli P hP, S.hermitian P hP, hp, hfix P hP⟩
  · rintro ⟨hv, P, hp, hh, hne, hfix⟩
    exact unary_stabilizer_of_pauli v hv P hp hh hne hfix

end AmplitudeNorm.CompactRecovery
