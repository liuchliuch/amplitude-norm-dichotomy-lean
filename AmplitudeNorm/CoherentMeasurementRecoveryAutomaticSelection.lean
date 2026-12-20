import AmplitudeNorm.CoherentMeasurementRecoveryAutomaticStep

/-! Automatic sequential rank-preserving boundary selection from an original
homogeneous total witness. No recursive certificate is an input. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial
variable {σ : Type*}

/-- Rank witnesses for the selected sequence, retained as literal NONZERO
polynomials in the untouched variables. This is an output, never a hypothesis
of the automatic selection theorem. -/
def SelectedPolynomialBranch (partner : (ℂ × ℂ) → (ℂ × ℂ)) :
    (n : ℕ) → Matrix (Bits (n+1)) (Bits 1) (MvPolynomial σ ℂ) →
      (Fin n → ℂ × ℂ) → Prop
  | 0, A, _ => A.det ≠ 0
  | n+1, A, E =>
      (∃ rows : Bits 1 → Bits (n+1),
        ((pinRows A (fun b => C (if b then (E 0).2 else (E 0).1))).submatrix rows id).det ≠ 0 ∧
        ((pinRows A (fun b => C (if b then (partner (E 0)).2 else (partner (E 0)).1))).submatrix rows id).det ≠ 0) ∧
      SelectedPolynomialBranch partner n
        (pinRows A (fun b => C (if b then (E 0).2 else (E 0).1))) (fun i => E i.succ)

@[simp] theorem baseLift_zero (P : MvPolynomial σ ℂ) : baseLift 0 P = P := by
  change MvPolynomial.rename id P = P
  exact MvPolynomial.rename_id_apply P

@[simp] theorem formalOutput_zero (A : Matrix (Bits 1) (Bits 1) (MvPolynomial σ ℂ)) :
    formalOutput 0 A = A := by
  funext i j
  exact baseLift_zero (A i j)

/-- Starting from a nonzero original multihomogeneous witness divisible by the
final determinant, automatically select all output effects. Every child on
BOTH outcomes has a nonzero polynomial minor, the final determinant remains
nonzero, and the original witness remains a nonzero polynomial. The optional
free input stays among σ throughout the induction. -/
theorem select_original_rank_preserving_branch {G : Library} (Q : RaySupply G)
    (n : ℕ) (A : Matrix (Bits (n+1)) (Bits 1) (MvPolynomial σ ℂ))
    (H : MvPolynomial (BoundaryVariables σ n) ℂ) (d : Fin n → ℕ)
    (hh : BoundaryHomogeneous n H d) (hH : H ≠ 0)
    (hdiv : (formalOutput n A).det ∣ H) :
    ∃ E : Fin n → ℂ × ℂ, (∀ i, E i ∈ Q.rays) ∧
      SelectedPolynomialBranch Q.partner n A E ∧ specializeBoundaries n H E ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_, hH⟩
    change A.det ≠ 0
    intro hz
    rw [formalOutput_zero, hz, zero_dvd_iff] at hdiv
    exact hH hdiv
  | succ n ih =>
    obtain ⟨v, hv, rows, h0, h1, hW, hdiv'⟩ := select_automatic_step Q n A H d hh hH hdiv
    obtain ⟨E, hE, hbranch, hw⟩ := ih
      (pinRows A (fun b => C (if b then v.2 else v.1)))
      (specializePair H v) (fun i => d i.succ) (hh.specialize v) hW hdiv'
    refine ⟨Fin.cons v E, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hv
      · exact hE j
    · exact ⟨⟨rows, h0, h1⟩, hbranch⟩
    · simpa only [specializeBoundaries, Fin.cons_zero, Fin.cons_succ] using hw

/-- The requested P*detT interface. The only degree hypothesis is literal
multihomogeneity of the original total polynomial; there is no selected-rank,
minor-existence, or recursive-certificate premise. -/
theorem select_from_total_witness {G : Library} (Q : RaySupply G)
    (n : ℕ) (A : Matrix (Bits (n+1)) (Bits 1) (MvPolynomial σ ℂ))
    (P : MvPolynomial (BoundaryVariables σ n) ℂ) (d : Fin n → ℕ)
    (hh : BoundaryHomogeneous n (P * (formalOutput n A).det) d)
    (hP : P * (formalOutput n A).det ≠ 0) :
    ∃ E : Fin n → ℂ × ℂ, (∀ i, E i ∈ Q.rays) ∧
      SelectedPolynomialBranch Q.partner n A E ∧
      specializeBoundaries n (P * (formalOutput n A).det) E ≠ 0 :=
  select_original_rank_preserving_branch Q n A _ d hh hP (dvd_mul_left _ _)

end AmplitudeNorm.CoherentMeasurementRecovery
