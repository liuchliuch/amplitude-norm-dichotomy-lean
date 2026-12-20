import AmplitudeNorm.CompactResumeStabilizerCosets

/-! Logical Pauli operators extracted from a half-overlap pair of stabilizer
states. This is the missing algebraic core of the paper's stabilizer
superposition lemma: the operators are derived from literal finite signed
Pauli groups, not postulated as a logical-code interface. -/
noncomputable section
namespace AmplitudeNorm.CompactStabilizer
open PauliCentralizer PauliAlgebra CliffordStabilizers
variable {n : ℕ}

namespace SignedGroup

/-- An index-two intersection is a proper subgroup on either side. -/
theorem exists_outside_of_index_two (S T : SignedGroup n)
    (hcard : S.carrier.card = 2 * (S.carrier ∩ T.carrier).card) :
    ∃ P ∈ S.carrier, P ∉ T.carrier := by
  classical
  by_contra! h
  have he : S.carrier ∩ T.carrier = S.carrier :=
    Finset.inter_eq_left.mpr h
  rw [he] at hcard
  have hp := S.card_pos
  omega

/-- The action of any noncommon stabilizer is determined by the rank-one
projector of its own state and the index-two coset decomposition. -/
theorem logical_reflection (S T : SignedGroup n)
    (hcard : S.carrier.card = 2 * (S.carrier ∩ T.carrier).card)
    (hmax : S.carrier.card = 2^n)
    (v w : Bits n → ℂ) (hnv : IsNormalized v)
    (hv : ∀ P ∈ S.carrier, P.mulVec v = v)
    (hw : ∀ Q ∈ T.carrier, Q.mulVec w = w)
    {P : QMatrix n} (hP : P ∈ S.carrier) (hPT : P ∉ T.carrier) :
    P.mulVec w = (2 * overlap v w) • v - w := by
  have h := S.resume_double_average_mulVec T hcard hP hPT w
    (fun Q hQ => hw Q (Finset.mem_inter.mp hQ).2)
  rw [average_eq_density S hmax v hnv hv, resume_density_mulVec, smul_smul] at h
  exact eq_sub_of_add_eq (by simpa only [add_comm] using h.symm)

end SignedGroup

theorem normalized_ne_zero {v : Bits n → ℂ} (hv : IsNormalized v) : v ≠ 0 := by
  intro h
  simpa [IsNormalized, h] using hv

/-- The orthogonal companion specified by a half-overlap pair. Unlike a
phase-quotiented statement this definition retains the exact relative phase. -/
def halfOverlapCompanion (v w : Bits n → ℂ) : Bits n → ℂ :=
  (2 * overlap w v) • w - v

/-- A pair of stabilizer states with squared overlap one half determines
literal anticommuting Hermitian Pauli operators with the four required
logical action equations. No Pauli dimension or maximality axiom is used. -/
theorem half_overlap_logical_paulis
    (v w : Bits n → ℂ) (hv : IsStabilizerState v) (hw : IsStabilizerState w)
    (ho : Complex.normSq (overlap v w) = 1/2) :
    ∃ S T : SignedGroup n, ∃ P Q : QMatrix n,
      S.carrier.card = 2^n ∧ T.carrier.card = 2^n ∧
      S.carrier.card = 2 * (S.carrier ∩ T.carrier).card ∧
      P ∈ S.carrier ∧ P ∉ T.carrier ∧ Q ∈ T.carrier ∧ Q ∉ S.carrier ∧
      IsPauli P ∧ IsPauli Q ∧ P.conjTranspose = P ∧ Q.conjTranspose = Q ∧
      P * Q = -(Q * P) ∧
      P.mulVec v = v ∧ P.mulVec (halfOverlapCompanion v w) = -halfOverlapCompanion v w ∧
      Q.mulVec v = halfOverlapCompanion v w ∧ Q.mulVec (halfOverlapCompanion v w) = v ∧
      (∀ R ∈ S.carrier ∩ T.carrier,
        R.mulVec v = v ∧ R.mulVec (halfOverlapCompanion v w) = halfOverlapCompanion v w ∧
        R * P = P * R ∧ R * Q = Q * R) := by
  classical
  obtain ⟨hnv, S, hS, hSv⟩ := hv
  obtain ⟨hnw, T, hT, hTw⟩ := hw
  obtain ⟨hSi, hTi⟩ := resume_half_overlap_index_two S T hS hT v w hnv hnw hSv hTw ho
  obtain ⟨P, hP, hPT⟩ := S.exists_outside_of_index_two T hSi
  have hTi' : T.carrier.card = 2 * (T.carrier ∩ S.carrier).card := by
    simpa only [Finset.inter_comm] using hTi
  obtain ⟨Q, hQ, hQS⟩ := T.exists_outside_of_index_two S hTi'
  have hPv : P.mulVec v = v := hSv P hP
  have hPw := S.logical_reflection T hSi hS v w hnv hSv hTw hP hPT
  have hQv : Q.mulVec v = halfOverlapCompanion v w :=
    T.logical_reflection S hTi' hT w v hnw hTw hSv hQ hQS
  have hQb : Q.mulVec (halfOverlapCompanion v w) = v := by
    rw [← hQv, Matrix.mulVec_mulVec, T.square hQ, Matrix.one_mulVec]
  have hprod : overlap w v * overlap v w = (1/2 : ℂ) := by
    rw [← overlap_star]
    change (starRingEnd ℂ) (overlap v w) * overlap v w = (1/2 : ℂ)
    rw [← Complex.normSq_eq_conj_mul_self, ho]
    norm_num
  have hPb : P.mulVec (halfOverlapCompanion v w) = -halfOverlapCompanion v w := by
    rw [halfOverlapCompanion, Matrix.mulVec_sub, Matrix.mulVec_smul, hPw, hPv]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    linear_combination 4 * v i * hprod
  have hb : halfOverlapCompanion v w ≠ 0 := by
    intro h
    have hz : v = 0 := by simpa only [h, Matrix.mulVec_zero] using hQb.symm
    exact normalized_ne_zero hnv hz
  have hac : P * Q = -(Q * P) := by
    rcases commute_or_anticommute (S.pauli P hP) (T.pauli Q hQ) with hc | hc
    · have he := congrArg (fun M : QMatrix n => M.mulVec v) hc
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQv, hPv, hPb, hQv] at he
      apply False.elim
      apply hb
      ext i
      have hi := congrFun he i
      change -halfOverlapCompanion v w i = halfOverlapCompanion v w i at hi
      change halfOverlapCompanion v w i = 0
      linear_combination -hi / 2
    · exact hc
  refine ⟨S, T, P, Q, hS, hT, hSi, hP, hPT, hQ, hQS,
    S.pauli P hP, T.pauli Q hQ, S.hermitian P hP, T.hermitian Q hQ,
    hac, hPv, hPb, hQv, hQb, ?_⟩
  intro R hR
  obtain ⟨hRS, hRT⟩ := Finset.mem_inter.mp hR
  refine ⟨hSv R hRS, ?_, S.commute hRS hP, T.commute hRT hQ⟩
  rw [halfOverlapCompanion, Matrix.mulVec_sub, Matrix.mulVec_smul, hTw R hRT, hSv R hRS]

end AmplitudeNorm.CompactStabilizer
