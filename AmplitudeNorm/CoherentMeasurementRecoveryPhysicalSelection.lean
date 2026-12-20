import AmplitudeNorm.CoherentMeasurementRecoveryFreeParameter

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial CoherentControl ProjectiveGrid
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

def freeEval (s : ℂ × ℂ) : MvPolynomial Bool ℂ →+* ℂ :=
  eval (fun b => if b then s.2 else s.1)

theorem eval_pin_effect {n : ℕ}
    (A : Matrix (Bits (n+1)) (Bits 1) (MvPolynomial Bool ℂ)) (v s : ℂ × ℂ)
    (e : UnaryEffect) (hc : ∀ b, e Fin.elim0 (fun _ => b) = if b then v.2 else v.1) :
    (pinRows A (fun b => C (if b then v.2 else v.1))).map (freeEval s) =
      measureMatrix (A.map (freeEval s)) e := by
  funext y x
  simp [pinRows, measureMatrix_apply, hc, freeEval]

theorem eval_row_minor {m : Type*} [Fintype m]
    (A : Matrix m (Bits 1) (MvPolynomial Bool ℂ)) (rows : Bits 1 → m) (s : ℂ × ℂ) :
    freeEval s (A.submatrix rows id).det = ((A.map (freeEval s)).submatrix rows id).det :=
  (freeEval s).map_det (A.submatrix rows id)

/-- Convert the automatically selected polynomial rank witnesses into the
EXACT physical FullRankClosedBranch predicate outside one finite set of free
input rays. No selected branch or finite set is assumed. -/
theorem polynomial_branch_to_physical {G : Library} (Q : RaySupply G)
    (hcoord : ∀ v ∈ Q.rays, ∀ b,
      Q.effect v Fin.elim0 (fun _ => b) = if b then v.2 else v.1)
    (R : Set (ℂ × ℂ)) (hnz : ∀ s ∈ R, NonzeroRay s)
    (hdist : ∀ v ∈ R, ∀ w ∈ R, v ≠ w → DistinctRays v w)
    (n : ℕ) (A : Matrix (Bits (n+1)) (Bits 1) (MvPolynomial Bool ℂ))
    (D : ℕ) (hA : ∀ i j, FreeHomogeneous (A i j) D)
    (E : Fin n → ℂ × ℂ) (hE : ∀ i, E i ∈ Q.rays)
    (hb : SelectedPolynomialBranch Q.partner n A E) :
    ∃ B : Set (ℂ × ℂ), B.Finite ∧ B ⊆ R ∧ ∀ s ∈ R \ B,
      FullRankClosedBranch G n (A.map (freeEval s))
        (fun i => Q.effect (E i)) (fun i => Q.effect (Q.partner (E i))) := by
  induction n with
  | zero =>
    let B := {s ∈ R | freeEval s A.det = 0}
    refine ⟨B, finite_free_polynomial_zeros R hnz hdist A.det (D+D)
      (freeHomogeneous_support (freeHomogeneous_det A D hA)) hb, fun s hs => hs.1, ?_⟩
    intro s hs
    change ((A.map (freeEval s)).conjTranspose * A.map (freeEval s)).det ≠ 0
    apply gram_det_ne_zero_of_minor _ id
    have hd : freeEval s A.det ≠ 0 := fun h => hs.2 ⟨hs.1, h⟩
    simpa only [Matrix.submatrix_id_id] using
      (show ((A.map (freeEval s)).submatrix id id).det ≠ 0 from by
        rw [← eval_row_minor]
        simpa only [Matrix.submatrix_id_id] using hd)
  | succ n ih =>
    obtain ⟨⟨rows, hm0, hm1⟩, hb'⟩ := hb
    let A0 := pinRows A (fun b => C (if b then (E 0).2 else (E 0).1))
    let A1 := pinRows A (fun b => C (if b then (Q.partner (E 0)).2 else (Q.partner (E 0)).1))
    have hA0 := freeHomogeneous_pin A D hA (E 0)
    have hA1 := freeHomogeneous_pin A D hA (Q.partner (E 0))
    obtain ⟨B, hB, hBR, hbranch⟩ := ih A0 hA0 (fun i => E i.succ) (fun i => hE i.succ) hb'
    let Z0 := {s ∈ R | freeEval s (A0.submatrix rows id).det = 0}
    let Z1 := {s ∈ R | freeEval s (A1.submatrix rows id).det = 0}
    have hz0 : Z0.Finite := finite_free_polynomial_zeros R hnz hdist _ (D+D)
      (freeHomogeneous_support (freeHomogeneous_det _ D (fun i j => hA0 (rows i) j))) hm0
    have hz1 : Z1.Finite := finite_free_polynomial_zeros R hnz hdist _ (D+D)
      (freeHomogeneous_support (freeHomogeneous_det _ D (fun i j => hA1 (rows i) j))) hm1
    refine ⟨B ∪ Z0 ∪ Z1, (hB.union hz0).union hz1, ?_, ?_⟩
    · intro s hs
      rcases hs with (h | h) | h
      · exact hBR h
      · exact h.1
      · exact h.1
    · intro s hs
      have hsB : s ∈ R \ B := ⟨hs.1, fun h => hs.2 (Or.inl (Or.inl h))⟩
      have hv := hE 0
      have hov := Q.closed (E 0) hv
      have he0 := eval_pin_effect A (E 0) s (Q.effect (E 0)) (hcoord _ hv)
      have he1 := eval_pin_effect A (Q.partner (E 0)) s (Q.effect (Q.partner (E 0))) (hcoord _ hov)
      change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
      refine ⟨Q.available _ hv, Q.available _ hov, Q.effect_ne_zero _ hv,
        Q.effect_ne_zero _ hov, Q.orthogonal _ hv, ?_, ?_, ?_⟩
      · apply gram_det_ne_zero_of_minor _ rows
        rw [← he0, ← eval_row_minor]
        exact fun h => hs.2 (Or.inl (Or.inr ⟨hs.1, h⟩))
      · apply gram_det_ne_zero_of_minor _ rows
        rw [← he1, ← eval_row_minor]
        exact fun h => hs.2 (Or.inr ⟨hs.1, h⟩)
      · rw [← he0]
        exact hbranch s hsB

end AmplitudeNorm.CoherentMeasurementRecovery
