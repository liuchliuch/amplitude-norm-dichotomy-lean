import AmplitudeNorm.CoherentMeasurementRecoveryBranch

/-! Arbitrary-length, free-input-symbolic measurement selection.

`ParametricCertificate` is an algebraic certificate tree: it supplies literal
minor polynomial identities and residual nonzero coefficient witnesses at each
prefix. It does not supply selected rays, rank assertions, inverses, or a finite
exceptional set. The theorem below constructs those simultaneously from
the certificate tree. -/
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open CoherentControl ProjectiveGrid
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Physically available orthogonal rays, represented without an affine-chart
restriction. Infinitude is an explicit premise, not inferred from coherence. -/
structure RaySupply (G : Library) where
  rays : Set (ℂ × ℂ)
  infinite : rays.Infinite
  nonzero : ∀ v ∈ rays, NonzeroRay v
  distinct : ∀ v ∈ rays, ∀ w ∈ rays, v ≠ w → DistinctRays v w
  partner : (ℂ × ℂ) → (ℂ × ℂ)
  injective : Function.Injective partner
  closed : ∀ v ∈ rays, partner v ∈ rays
  effect : (ℂ × ℂ) → UnaryEffect
  available : ∀ v ∈ rays, effect v ∈ rectangularClosure G 1 0
  effect_ne_zero : ∀ v ∈ rays, effect v ≠ 0
  orthogonal : ∀ v ∈ rays,
    ∑ x, effect v Fin.elim0 x * star (effect (partner v) Fin.elim0 x) = 0

/-- Algebraic data retained at every prefix. The free input `s` is never chosen.
At a successor, the minor is a binary form in the measured effect, whose
coefficients are indexed by the free-input monomials. The independent witness
may index all remaining boundary monomials. Its nonvanishing permits continuing
with the residual certificate. -/
inductive ParametricCertificate {G : Library} (Q : RaySupply G) :
    (n : ℕ) → ((ℂ × ℂ) → Matrix (Bits (n+1)) (Bits 1) ℂ) →
      ((Fin n → UnaryEffect) → (ℂ × ℂ) → ℂ) → Prop
  | terminal (A : (ℂ × ℂ) → QMatrix 1)
      (W : (Fin 0 → UnaryEffect) → (ℂ × ℂ) → ℂ)
      (d e : ℕ) (detForm : Fin (d+1) → ℂ) (testForm : Fin (e+1) → ℂ)
      (hd : detForm ≠ 0) (hw : testForm ≠ 0)
      (hdet : ∀ s, (A s).det = binaryEval d detForm s)
      (htest : ∀ E s, W E s = binaryEval e testForm s) :
      ParametricCertificate Q 0 A W
  | step {n : ℕ} (A : (ℂ × ℂ) → Matrix (Bits (n+2)) (Bits 1) ℂ)
      (W : (Fin (n+1) → UnaryEffect) → (ℂ × ℂ) → ℂ)
      (ds de dw count : ℕ)
      (minor : Fin (ds+1) → Fin (de+1) → ℂ)
      (witness : Fin count → Fin (dw+1) → ℂ)
      (hm : ∃ i, minor i ≠ 0) (hw : ∃ i, witness i ≠ 0)
      (rows : Bits 1 → Bits (n+1))
      (hminor : ∀ s v, v ∈ Q.rays →
        ((measureMatrix (A s) (Q.effect v)).submatrix rows id).det =
          binaryEval ds (fun i => binaryEval de (minor i) v) s)
      (next : ∀ v, v ∈ Q.rays → (∃ i, binaryEval dw (witness i) v ≠ 0) →
        ParametricCertificate Q n (fun s => measureMatrix (A s) (Q.effect v))
          (fun E s => W (Fin.cons (Q.effect v) E) s)) :
      ParametricCertificate Q (n+1) A W

/-- Select all measurement effects before specializing the free input. Outside
one finite exceptional set, every prefix has BOTH full-rank orthogonal children
and the original final witness is nonzero. -/
theorem select_parametric_branch {G : Library} (Q : RaySupply G)
    (R : Set (ℂ × ℂ)) (hnz : ∀ s ∈ R, NonzeroRay s)
    (hdist : ∀ v ∈ R, ∀ w ∈ R, v ≠ w → DistinctRays v w)
    {n : ℕ} {A : (ℂ × ℂ) → Matrix (Bits (n+1)) (Bits 1) ℂ}
    {W : (Fin n → UnaryEffect) → (ℂ × ℂ) → ℂ}
    (cert : ParametricCertificate Q n A W) :
    ∃ E F : Fin n → UnaryEffect, ∃ B : Set (ℂ × ℂ),
      B.Finite ∧ B ⊆ R ∧ ∀ s ∈ R \ B,
        FullRankClosedBranch G n (A s) E F ∧ W E s ≠ 0 := by
  classical
  induction cert with
  | terminal A W d e detForm testForm hd hw hdet htest =>
    let D := {s ∈ R | binaryEval d detForm s = 0}
    let H := {s ∈ R | binaryEval e testForm s = 0}
    refine ⟨Fin.elim0, Fin.elim0, D ∪ H,
      (finite_binary_zeros R hnz hdist d detForm hd).union
        (finite_binary_zeros R hnz hdist e testForm hw), ?_, ?_⟩
    · intro s hs
      exact hs.elim (fun h => h.1) (fun h => h.1)
    · intro s hs
      have hd' : (A s).det ≠ 0 := by
        rw [hdet]
        exact fun h => hs.2 (Or.inl ⟨hs.1, h⟩)
      refine ⟨?_, ?_⟩
      · exact gram_det_ne_zero_of_minor (A s) id (by simpa using hd')
      · rw [htest]
        exact fun h => hs.2 (Or.inr ⟨hs.1, h⟩)
  | @step n A W ds de dw count minor witness hm hw rows hminor next ih =>
    obtain ⟨v, hv, hov, hm0, hm1, hw0⟩ :=
      exists_pair_preserving_residuals Q.rays Q.infinite Q.nonzero Q.distinct
        Q.partner Q.injective Q.closed de dw minor witness hm hw
    have hc0 : (fun i => binaryEval de (minor i) v) ≠ 0 := by
      intro h
      obtain ⟨i, hi⟩ := hm0
      exact hi (congrFun h i)
    have hc1 : (fun i => binaryEval de (minor i) (Q.partner v)) ≠ 0 := by
      intro h
      obtain ⟨i, hi⟩ := hm1
      exact hi (congrFun h i)
    obtain ⟨E, F, B, hB, hBR, hbranch⟩ := ih v hv hw0
    let D := {s ∈ R | binaryEval ds (fun i => binaryEval de (minor i) v) s = 0}
    let H := {s ∈ R | binaryEval ds (fun i => binaryEval de (minor i) (Q.partner v)) s = 0}
    refine ⟨Fin.cons (Q.effect v) E, Fin.cons (Q.effect (Q.partner v)) F,
      B ∪ D ∪ H, (hB.union (finite_binary_zeros R hnz hdist ds _ hc0)).union
        (finite_binary_zeros R hnz hdist ds _ hc1), ?_, ?_⟩
    · intro s hs
      rcases hs with (h | h) | h
      · exact hBR h
      · exact h.1
      · exact h.1
    · intro s hs
      have hsB : s ∈ R \ B := ⟨hs.1, fun h => hs.2 (Or.inl (Or.inl h))⟩
      obtain ⟨hb, hw⟩ := hbranch s hsB
      refine ⟨?_, hw⟩
      change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
      simp only [Fin.cons_zero, Fin.cons_succ]
      refine ⟨Q.available v hv, Q.available _ hov, Q.effect_ne_zero v hv,
        Q.effect_ne_zero _ hov, Q.orthogonal v hv, ?_, ?_, hb⟩
      · apply gram_det_ne_zero_of_minor _ rows
        rw [hminor s v hv]
        exact fun h => hs.2 (Or.inl (Or.inr ⟨hs.1, h⟩))
      · apply gram_det_ne_zero_of_minor _ rows
        rw [hminor s _ hov]
        exact fun h => hs.2 (Or.inr ⟨hs.1, h⟩)

/-- The selected effects work for every allowed free input outside the same
finite set. Gram inversion is delegated to the existing physical theorem. -/
theorem select_parametric_reversible_branch {G : Library} (Q : RaySupply G)
    (R : Set (ℂ × ℂ)) (hnz : ∀ s ∈ R, NonzeroRay s)
    (hdist : ∀ v ∈ R, ∀ w ∈ R, v ≠ w → DistinctRays v w)
    {n : ℕ} {A : (ℂ × ℂ) → Matrix (Bits (n+1)) (Bits 1) ℂ}
    {W : (Fin n → UnaryEffect) → (ℂ × ℂ) → ℂ}
    (cert : ParametricCertificate Q n A W)
    (hA : ∀ s ∈ R, A s ∈ rectangularClosure G 1 (n+1))
    (hiso : ∀ s ∈ R, ∃ c : ℝ, 0 < c ∧ (A s).conjTranspose * A s = (c : ℂ) • 1) :
    ∃ E : Fin n → UnaryEffect, ∃ B : Set (ℂ × ℂ), B.Finite ∧ B ⊆ R ∧
      ∀ s ∈ R \ B, W E s ≠ 0 ∧
        measureClosedToUnary n (A s) E ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
        (measureClosedToUnary n (A s) E)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  obtain ⟨E, F, B, hB, hBR, hbranch⟩ := select_parametric_branch Q R hnz hdist cert
  refine ⟨E, B, hB, hBR, ?_⟩
  intro s hs
  obtain ⟨hb, hw⟩ := hbranch s hs
  obtain ⟨c, hc, his⟩ := hiso s hs.1
  exact ⟨hw, full_rank_closed_orthogonal_branch_reversible n (A s) E F
    (hA s hs.1) c hc his hb⟩

end AmplitudeNorm.CoherentMeasurementRecovery
