import AmplitudeNorm.CoherentMeasurementRecoveryPhysicalSelection

/-! Generic inverses with a symbolic free input, automatically selected from
an infinite supply of orthogonal available rays. No branch or certificate tree
is assumed. Structural polynomial homogeneity and initial physical isometry
hypotheses are explicit; infinitude of the supply is not derived here. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial CoherentControl ProjectiveGrid
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {σ : Type*}

theorem specializeBoundaries_mul (n : ℕ)
    (P Q : MvPolynomial (BoundaryVariables σ n) ℂ) (E : Fin n → ℂ × ℂ) :
    specializeBoundaries n (P*Q) E = specializeBoundaries n P E * specializeBoundaries n Q E := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [specializeBoundaries, specializePair_mul]
    exact ih _ _ _

/-- Full sequential generic inversion with the original witness retained.
All effects are chosen once; the free input remains symbolic during selection.
Outside one finite exceptional set BOTH children of every prefix are full rank,
and the selected unary map and its inverse lie in genuine physical closure.

The total witness is the literal P times the actual symbolic final determinant.
Its multihomogeneity is expressed on original polynomial support, not as a
recursive certificate. The matrix entries have one common free-input degree,
as holds for fixed ancillas (degree zero) or one free product input (degree one).
-/
theorem generic_inversion_with_free_input {G : Library} (Q : RaySupply G)
    (hcoord : ∀ v ∈ Q.rays, ∀ b,
      Q.effect v Fin.elim0 (fun _ => b) = if b then v.2 else v.1)
    (R : Set (ℂ × ℂ)) (hnz : ∀ s ∈ R, NonzeroRay s)
    (hdist : ∀ v ∈ R, ∀ w ∈ R, v ≠ w → DistinctRays v w)
    (n : ℕ) (A : Matrix (Bits (n+1)) (Bits 1) (MvPolynomial Bool ℂ))
    (D : ℕ) (hA : ∀ i j, FreeHomogeneous (A i j) D)
    (P : MvPolynomial (BoundaryVariables Bool n) ℂ)
    (d : Fin n → ℕ) (Wdegree : ℕ)
    (hh : BoundaryHomogeneous n (P * (formalOutput n A).det) d)
    (hfree : ∀ a ∈ (P * (formalOutput n A).det).support,
      a (baseVariable n false) + a (baseVariable n true) = Wdegree)
    (hW : P * (formalOutput n A).det ≠ 0)
    (hphysical : ∀ s ∈ R, A.map (freeEval s) ∈ rectangularClosure G 1 (n+1))
    (hiso : ∀ s ∈ R, ∃ c : ℝ, 0 < c ∧
      (A.map (freeEval s)).conjTranspose * A.map (freeEval s) = (c : ℂ) • 1) :
    ∃ E : Fin n → ℂ × ℂ, (∀ i, E i ∈ Q.rays) ∧
      ∃ B : Set (ℂ × ℂ), B.Finite ∧ B ⊆ R ∧ ∀ s ∈ R \ B,
        freeEval s (specializeBoundaries n P E) ≠ 0 ∧
        FullRankClosedBranch G n (A.map (freeEval s))
          (fun i => Q.effect (E i)) (fun i => Q.effect (Q.partner (E i))) ∧
        measureClosedToUnary n (A.map (freeEval s)) (fun i => Q.effect (E i)) ∈
          PhysicalFlowClosure.physicalClosure G 1 ∧
        (measureClosedToUnary n (A.map (freeEval s)) (fun i => Q.effect (E i)))⁻¹ ∈
          PhysicalFlowClosure.physicalClosure G 1 := by
  obtain ⟨E, hE, hb, hw⟩ := select_from_total_witness Q n A P d hh hW
  obtain ⟨B, hB, hBR, hbranch⟩ := polynomial_branch_to_physical Q hcoord R hnz hdist
    n A D hA E hE hb
  let Z := {s ∈ R | freeEval s (specializeBoundaries n (P * (formalOutput n A).det) E) = 0}
  have hZ : Z.Finite := finite_free_polynomial_zeros R hnz hdist _ Wdegree
    (specializeBoundaries_preserves_free_degree n _ d hh Wdegree hfree E) hw
  refine ⟨E, hE, B ∪ Z, hB.union hZ, ?_, ?_⟩
  · intro s hs
    exact hs.elim (fun h => hBR h) (fun h => h.1)
  · intro s hs
    have hsB : s ∈ R \ B := ⟨hs.1, fun h => hs.2 (Or.inl h)⟩
    have hw' : freeEval s (specializeBoundaries n (P * (formalOutput n A).det) E) ≠ 0 :=
      fun h => hs.2 (Or.inr ⟨hs.1, h⟩)
    rw [specializeBoundaries_mul, map_mul] at hw'
    have hb' := hbranch s hsB
    obtain ⟨c, hc, his⟩ := hiso s hs.1
    exact ⟨left_ne_zero_of_mul hw', hb', full_rank_closed_orthogonal_branch_reversible n
      (A.map (freeEval s)) (fun i => Q.effect (E i)) (fun i => Q.effect (Q.partner (E i)))
      (hphysical s hs.1) c hc his hb'⟩

end AmplitudeNorm.CoherentMeasurementRecovery
