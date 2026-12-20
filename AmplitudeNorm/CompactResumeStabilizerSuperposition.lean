import AmplitudeNorm.CompactResumeStabilizerHead

/-! A constructive signed-Pauli-group proof of stabilizer superposition.
The two new generators are literal first-bit/logical Pauli products. -/
noncomputable section
namespace AmplitudeNorm.CompactStabilizer
open PauliCentralizer PauliAlgebra CliffordStabilizers
open CircuitUnitarity CliffordPlacement PauliPlacementRestriction
variable {n : ℕ}

theorem joinState_left {a b c d : Bits n → ℂ} (h : joinState a b = joinState c d) : a = c := by
  funext x
  simpa only [joinState_cons, Bool.false_eq_true, ite_false] using congrFun h (Fin.cons false x)

theorem joinState_right {a b c d : Bits n → ℂ} (h : joinState a b = joinState c d) : b = d := by
  funext x
  simpa only [joinState_cons, ite_true] using congrFun h (Fin.cons true x)

theorem joinState_ne_zero_left {a b : Bits n → ℂ} (ha : a ≠ 0) : joinState a b ≠ 0 := by
  intro h
  apply ha
  funext x
  simpa only [joinState_cons, Bool.false_eq_true, ite_false, Pi.zero_apply] using
    congrFun h (Fin.cons false x)

theorem logical_superposition_group (S : SignedGroup n)
    (hcard : 2 * S.carrier.card = 2^n)
    (a b : Bits n → ℂ) (ha : a ≠ 0)
    (P Q : QMatrix n) (hp : IsPauli P) (hq : IsPauli Q)
    (hhp : P.conjTranspose = P) (hhq : Q.conjTranspose = Q)
    (hac : P*Q = -(Q*P))
    (hPa : P.mulVec a = a) (hPb : P.mulVec b = -b)
    (hQa : Q.mulVec a = b) (hQb : Q.mulVec b = a)
    (hS : ∀ R ∈ S.carrier, R.mulVec a = a ∧ R.mulVec b = b ∧ R*P = P*R ∧ R*Q = Q*R) :
    ∃ T : SignedGroup (n+1), T.carrier.card = 2^(n+1) ∧
      ∀ R ∈ T.carrier, R.mulVec (joinState a b) = joinState a b := by
  classical
  let S0 := S.lift (tailPorts n)
  let v := joinState a b
  have hv : v ≠ 0 := joinState_ne_zero_left ha
  have h0 : ∀ R ∈ S0.carrier, R.mulVec v = v := by
    intro R hR
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hR
    rw [lift_joinState, (hS D hD).1, (hS D hD).2.1]
  have hz : (logicalZ P).mulVec v = v := by
    rw [logicalZ_joinState, hPa, hPb, neg_neg]
  have hx : (logicalX Q).mulVec v = v := by
    rw [logicalX_joinState, hQa, hQb]
  have hzc : ∀ R ∈ S0.carrier, logicalZ P * R = R * logicalZ P := by
    intro R hR
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hR
    exact logicalZ_commute_lift (hS D hD).2.2.1.symm
  have hxc : ∀ R ∈ S0.carrier, logicalX Q * R = R * logicalX Q := by
    intro R hR
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hR
    exact logicalX_commute_lift (hS D hD).2.2.2.symm
  have hzout : logicalZ P ∉ S0.carrier := by
    intro h
    obtain ⟨D, hD, he⟩ := Finset.mem_image.mp h
    have ht := congrArg (fun M : QMatrix (n+1) => M.mulVec (joinState 0 a)) he
    rw [lift_joinState, Matrix.mulVec_zero, (hS D hD).1,
      logicalZ_joinState, Matrix.mulVec_zero, hPa] at ht
    have hn := joinState_right ht
    apply ha
    ext i
    have hi := congrFun hn i
    change a i = -a i at hi
    change a i = 0
    linear_combination hi / 2
  let S1 := S0.adjoin (logicalZ P) (logicalZ_pauli hp) (logicalZ_hermitian hhp) hzc v hv h0 hz
  have h1 : ∀ R ∈ S1.carrier, R.mulVec v = v :=
    S0.adjoin_fixes _ _ _ _ _ _ _ _
  have hxc1 : ∀ R ∈ S1.carrier, logicalX Q * R = R * logicalX Q := by
    intro R hR
    rcases Finset.mem_union.mp hR with hR | hR
    · exact hxc R hR
    · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hR
      calc
        _ = (logicalX Q * logicalZ P) * D := (Matrix.mul_assoc _ _ _).symm
        _ = (logicalZ P * logicalX Q) * D := by rw [logicalZX_commute hac]
        _ = logicalZ P * (D * logicalX Q) := by rw [Matrix.mul_assoc, hxc D hD]
        _ = _ := (Matrix.mul_assoc _ _ _).symm
  have hxout : logicalX Q ∉ S1.carrier := by
    have htag0 : ∀ R ∈ S0.carrier, R.mulVec (joinState a 0) = joinState a 0 := by
      intro R hR
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hR
      rw [lift_joinState, (hS D hD).1, Matrix.mulVec_zero]
    have htagz : (logicalZ P).mulVec (joinState a 0) = joinState a 0 := by
      rw [logicalZ_joinState, hPa, Matrix.mulVec_zero, neg_zero]
    intro h
    have htag : (logicalX Q).mulVec (joinState a 0) = joinState a 0 := by
      rcases Finset.mem_union.mp h with h | h
      · exact htag0 _ h
      · obtain ⟨D, hD, he⟩ := Finset.mem_image.mp h
        rw [← he, ← Matrix.mulVec_mulVec, htag0 D hD, htagz]
    rw [logicalX_joinState, Matrix.mulVec_zero, hQa] at htag
    exact ha (joinState_left htag).symm
  let S2 := S1.adjoin (logicalX Q) (logicalX_pauli hq) (logicalX_hermitian hhq) hxc1 v hv h1 hx
  refine ⟨S2, ?_, S1.adjoin_fixes _ _ _ _ _ _ _ _⟩
  have hc1 : S1.carrier.card = 2 * S0.carrier.card := S0.adjoin_card _ _ _ _ _ _ _ _ hzout
  have hc2 : S2.carrier.card = 2 * S1.carrier.card := S1.adjoin_card _ _ _ _ _ _ _ _ hxout
  have hc0 : S0.carrier.card = S.carrier.card := S.lift_card (tailPorts n)
  rw [hc2, hc1, hc0, hcard, pow_succ, Nat.mul_comm]

/-- The entire new maximal stabilizer group is obtained from two stabilizer
states with squared overlap one half, with no abstract code premises. -/
theorem half_overlap_superposition_group (a c : Bits n → ℂ)
    (ha : IsStabilizerState a) (hc : IsStabilizerState c)
    (ho : Complex.normSq (overlap a c) = 1/2) :
    ∃ T : SignedGroup (n+1), T.carrier.card = 2^(n+1) ∧
      ∀ R ∈ T.carrier,
        R.mulVec (joinState a (halfOverlapCompanion a c)) = joinState a (halfOverlapCompanion a c) := by
  obtain ⟨S, T, P, Q, hS, hT, hi, hP, hPT, hQ, hQS, hp, hq, hhp, hhq, hac,
    hPa, hPb, hQa, hQb, hshared⟩ := half_overlap_logical_paulis a c ha hc ho
  apply logical_superposition_group (S.inter T) (hi.symm.trans hS)
    a (halfOverlapCompanion a c) (normalized_ne_zero ha.1) P Q hp hq hhp hhq hac hPa hPb hQa hQb
  exact hshared

end AmplitudeNorm.CompactStabilizer
