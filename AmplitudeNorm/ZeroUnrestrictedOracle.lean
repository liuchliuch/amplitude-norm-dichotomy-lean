import AmplitudeNorm.RelationalOracle

/-! # Entirely unrestricted answers on zero amplitudes

The auxiliary typed relation permits any nonnegative rational at zero.
Every reduction query has nonzero amplitude. Completing the oracle at
zero therefore preserves the run and yields the paper's guarantee for
arbitrary binary answers of unrestricted length on zero inputs.
-/
namespace AmplitudeNorm.RelationalOracle

/-- Both rational-answer correctness and length are required only at nonzero
physical inputs. Zero inputs may receive any binary word. -/
def NonzeroAdmissibleWithBound {G : Library} (E : Encoding G) (K : ℝ)
    (p : Polynomial ℕ) (oracle : Word → Word) : Prop :=
  ∀ q i, E.decode q = some i → i.amplitude ≠ 0 →
    (∃ z, E.decodeRat (oracle q) = some z ∧ NormApprox K i.amplitude z) ∧
    (oracle q).length ≤ p.eval q.length

noncomputable def zeroCompletion {G : Library} (E : Encoding G) (oracle : Word → Word)
    (q : Word) : Word :=
  if ∃ i, E.decode q = some i ∧ i.amplitude = 0 then E.encodeRat 0 else oracle q

 theorem zeroCompletion_agrees {G : Library} (E : Encoding G) (oracle : Word → Word)
    (q : Word) (hq : NonzeroQuery E q) : zeroCompletion E oracle q = oracle q := by
  classical
  obtain ⟨i, hi, hn⟩ := hq
  have hz : ¬ ∃ j, E.decode q = some j ∧ j.amplitude = 0 := by
    rintro ⟨j,hj,hzero⟩
    have hij : i = j := Option.some.inj (hi.symm.trans hj)
    exact hn (hij ▸ hzero)
  exact ite_eq_right hz

 theorem zeroCompletion_admissible {G : Library} (E : Encoding G) (K : ℝ)
    (p : Polynomial ℕ) (oracle : Word → Word)
    (h : NonzeroAdmissibleWithBound E K p oracle) :
    AdmissibleWithBound E K (p + Polynomial.C (E.encodeRat 0).length)
      (zeroCompletion E oracle) := by
  classical
  constructor
  · intro q i hi
    by_cases hz : i.amplitude = 0
    · refine ⟨0, ?_, ?_⟩
      · simpa only [zeroCompletion, ite_eq_left (show ∃ j, E.decode q = some j ∧ j.amplitude = 0 from ⟨i,hi,hz⟩)] using E.faithfulRat 0
      · simp [hz, NormApprox]
    · rw [zeroCompletion_agrees E oracle q ⟨i,hi,hz⟩]
      exact (h q i hi hz).1
  · intro q i hi
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    by_cases hz : i.amplitude = 0
    · simp only [zeroCompletion, ite_eq_left (show ∃ j, E.decode q = some j ∧ j.amplitude = 0 from ⟨i,hi,hz⟩)]
      omega
    · rw [zeroCompletion_agrees E oracle q ⟨i,hi,hz⟩]
      exact (h q i hi hz).2.trans (Nat.le_add_right _ _)

/-- Strong endpoint: arbitrary binary answers and lengths at zero are allowed. -/
def ComputesUnrestrictedZero {G : Library} (E : Encoding G) (K : ℝ)
    (m : Machine) (f : Word → Word) : Prop :=
  ∀ answerBound : Polynomial ℕ, ∃ runtimeBound : Polynomial ℕ,
    ∀ oracle, NonzeroAdmissibleWithBound E K answerBound oracle → ∀ x, ∃ steps cost qs,
      m.Run oracle (m.initial x) (m.final (f x)) steps cost qs ∧
      cost ≤ runtimeBound.eval x.length ∧ ∀ q a, (q,a) ∈ qs → NonzeroQuery E q

/-- A proof with the typed relation and nonzero transcripts automatically gives
the stronger unrestricted-zero endpoint, with the exact same finite machine. -/
theorem Computes.unrestrictedZero {G : Library} {E : Encoding G} {K : ℝ}
    {m : Machine} {f : Word → Word} (h : Computes E K m f) :
    ComputesUnrestrictedZero E K m f := by
  intro p
  obtain ⟨t,ht⟩ := h (p + Polynomial.C (E.encodeRat 0).length)
  refine ⟨t, ?_⟩
  intro oracle ho x
  obtain ⟨s,c,qs,hr,hc,hq⟩ := ht (zeroCompletion E oracle)
    (zeroCompletion_admissible E K p oracle ho) x
  refine ⟨s,c,qs,?_,hc,hq⟩
  apply hr.changeOracle
  intro q a ha
  have he := transcript_answers hr q a ha
  rw [zeroCompletion_agrees E oracle q (hq q a ha)] at he
  exact he

end AmplitudeNorm.RelationalOracle
