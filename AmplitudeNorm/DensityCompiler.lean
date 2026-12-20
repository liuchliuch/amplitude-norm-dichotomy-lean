import AmplitudeNorm.MatrixAtlasCompiler
import AmplitudeNorm.FiniteCompilerField

/-! Preparatory numerical facts for eliminating atlas hypotheses from the
actual polynomial-time contracting compiler. -/
namespace AmplitudeNorm.DensityCompiler
open scoped MatrixGroups
open BackwardWordAlgorithm ProjectiveWords

/-- A fixed finite target family fits inside a strictly positive rational ball. -/
theorem rational_target_radius {n u : ℕ} (seed : Fin u → Fin n → ℂ) :
    ∃ R : ℚ, 0 < R ∧ ∀ r, ‖(WithLp.toLp 2 (seed r) : EuclideanSpace ℂ (Fin n))‖ ≤ (R : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ r, ‖(WithLp.toLp 2 (seed r) : EuclideanSpace ℂ (Fin n))‖)
  refine ⟨(N : ℚ) + 1, by positivity, ?_⟩
  intro r
  have hr : ‖(WithLp.toLp 2 (seed r) : EuclideanSpace ℂ (Fin n))‖ ≤
      ∑ j, ‖(WithLp.toLp 2 (seed j) : EuclideanSpace ℂ (Fin n))‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (WithLp.toLp 2 (seed j) : EuclideanSpace ℂ (Fin n))) (Finset.mem_univ r)
  push_cast
  linarith

 theorem centers_lift {n t : ℕ} (F : AlgebraicDataField)
    (A : Fin t → GL (Option (Fin n)) ℂ)
    (AF : Fin t → GL (Option (Fin n)) F.fixedField)
    (hA : ∀ i, complexMatrix F (AF i) = A i) (i : Fin t) :
    tail F (centers F AF i) = WithLp.toLp 2 (action (A i).val 0) := by
  change WithLp.toLp 2 (realize F (action (AF i).val 0)) = _
  rw [← action_realize, hA]
  rfl

 theorem euclideanAction_lift {n t : ℕ} (F : AlgebraicDataField)
    (A : Fin t → GL (Option (Fin n)) ℂ)
    (AF : Fin t → GL (Option (Fin n)) F.fixedField)
    (hA : ∀ i, complexMatrix F (AF i) = A i) (i : Fin t) (z : EuclideanSpace ℂ (Fin n)) :
    euclideanAction F (AF i) z = WithLp.toLp 2 (action (A i).val z.ofLp) := by
  simp only [euclideanAction, hA]

/-- Actual polynomial-time positive-word compiler from projective SL closure
and algebraic matrix entries, for a fixed finite algebraic target family.
All geometric and numerical-field premises of the machine theorem are
constructed in the proof. The upstream projective density premise is explicit. -/
theorem from_projective_SL {n u : ℕ}
    (S : Set (GL (Option (Fin n)) ℂ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin n)) ℂ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (seed : Fin u → Fin n → ℂ) (hseed : ∀ r j, IsAlgebraic ℚ (seed r j)) :
    ∃ R : ℚ, 0 < R ∧ ∃ t : ℕ, ∃ A : Fin t → GL (Option (Fin n)) ℂ,
      ∃ f : Fin u → ℕ → List ℕ,
      (∀ i, ∃ B ∈ S, ∃ c : ℂ, c ≠ 0 ∧ IsAlgebraic ℚ c ∧ c • B.val = (A i).val) ∧
      (∀ r, PlanarHom.Complexity.FP PlanarHom.Complexity.BitEncoding.unaryNat
        PlanarHom.Complexity.BitEncoding.nat.list (f r)) ∧
      (∀ r k, ∃ w : List (Fin t), f r k = w.map Fin.val ∧ w.length = k ∧
        ‖ContractingWords.word (fun i (z : EuclideanSpace ℂ (Fin n)) =>
            WithLp.toLp 2 (action (A i).val z.ofLp)) w 0 -
          WithLp.toLp 2 (seed r)‖ ≤ (R : ℝ) * (1 / 3 : ℝ)^k) := by
  obtain ⟨R, hR, hbounds⟩ := rational_target_radius seed
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨t, A, fallback, hsource, hAalg, hnet, hpre, hden, hinv, hlip⟩ :=
    MatrixAtlasCompiler.finite_matrix_atlas S halg hdense R hRr
  obtain ⟨F, AF, SF, hAF, hSF⟩ := FiniteCompilerField.exists_shared_field A hAalg seed hseed
  have hc (i : Fin t) := centers_lift F A AF hAF i
  have hd : ∀ i y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ ≤ (R : ℝ) →
      denominator (complexMatrix F (AF i)).val y ≠ 0 := by
    intro i y hy
    rw [hAF]
    exact hden i y (by linarith)
  have hp : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin n)) - tail F (centers F AF i)‖ ≤ (R : ℝ) / 16 →
      ∃ y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ ≤ (R : ℝ) ∧
        action (complexMatrix F (AF i)).val y = z := by
    intro i z hz
    rw [hc] at hz
    simpa only [hAF] using hpre i z hz
  have hn : ∀ x : State (ι := Fin n) F, ‖tail F x‖ ≤ (R : ℝ) →
      ∃ i, ‖tail F x - tail F (centers F AF i)‖ < 3 * (R : ℝ) / 64 := by
    intro x hx
    obtain ⟨i, hi⟩ := hnet (tail F x) hx
    exact ⟨i, by rw [hc]; exact hi⟩
  have hi : ∀ i z, ‖z‖ ≤ 3 * (R : ℝ) → ‖euclideanAction F (AF i) z‖ ≤ 3 * (R : ℝ) := by
    intro i z hz
    rw [euclideanAction_lift F A AF hAF]
    exact hinv i z hz
  have hl : ∀ i z, ‖z‖ ≤ 3 * (R : ℝ) → ∀ v, ‖v‖ ≤ 3 * (R : ℝ) →
      ‖euclideanAction F (AF i) z - euclideanAction F (AF i) v‖ ≤ (1 / 3 : ℝ) * ‖z - v‖ := by
    intro i z hz v hv
    simp only [euclideanAction_lift F A AF hAF]
    exact hlip i z hz v hv
  have hs (r : Fin u) : ‖tail F (SF r)‖ ≤ (R : ℝ) := by
    simpa only [tail, hSF] using hbounds r
  let f : Fin u → ℕ → List ℕ := fun r k =>
    ((ContractingLoopMachine.body F (centers F AF) (fun i => (AF i)⁻¹.val)
      ((R / 16)^2) fallback)^[k] ([], SF r)).1.reverse
  refine ⟨R, hR, t, A, f, hsource, ?_, ?_⟩
  · intro r
    exact ContractingCompilerMachine.fp_compile F AF R hR fallback hd hp hn (SF r) (hs r)
  · intro r k
    have he := ContractingCompilerMachine.compile_error F AF R hR fallback hd hp hn hi hl (SF r) (hs r) k
    have hg : (fun i => euclideanAction F (AF i)) =
        (fun i (z : EuclideanSpace ℂ (Fin n)) => WithLp.toLp 2 (action (A i).val z.ofLp)) := by
      funext i z
      exact euclideanAction_lift F A AF hAF i z
    simpa only [hg, tail, hSF] using he

/-- The same machine with its constructed forward safety ball retained for physical realization. -/
theorem from_projective_SL_with_atlas {n u : ℕ}
    (S : Set (GL (Option (Fin n)) ℂ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin n)) ℂ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (seed : Fin u → Fin n → ℂ) (hseed : ∀ r j, IsAlgebraic ℚ (seed r j)) :
    ∃ R : ℚ, 0 < R ∧ ∃ t : ℕ, ∃ A : Fin t → GL (Option (Fin n)) ℂ,
      ∃ f : Fin u → ℕ → List ℕ,
      (∀ i, ∃ B ∈ S, ∃ c : ℂ, c ≠ 0 ∧ IsAlgebraic ℚ c ∧ c • B.val = (A i).val) ∧
      (∀ i y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ ≤ 3 * (R : ℝ) →
        denominator (A i).val y ≠ 0) ∧
      (∀ i (z : EuclideanSpace ℂ (Fin n)), ‖z‖ ≤ 3 * (R : ℝ) →
        ‖(WithLp.toLp 2 (action (A i).val z.ofLp) : EuclideanSpace ℂ (Fin n))‖ ≤ 3 * (R : ℝ)) ∧
      (∀ r, PlanarHom.Complexity.FP PlanarHom.Complexity.BitEncoding.unaryNat
        PlanarHom.Complexity.BitEncoding.nat.list (f r)) ∧
      (∀ r k, ∃ w : List (Fin t), f r k = w.map Fin.val ∧ w.length = k ∧
        ‖ContractingWords.word (fun i (z : EuclideanSpace ℂ (Fin n)) =>
            WithLp.toLp 2 (action (A i).val z.ofLp)) w 0 -
          WithLp.toLp 2 (seed r)‖ ≤ (R : ℝ) * (1 / 3 : ℝ)^k) := by
  obtain ⟨R, hR, hbounds⟩ := rational_target_radius seed
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨t, A, fallback, hsource, hAalg, hnet, hpre, hden, hinv, hlip⟩ :=
    MatrixAtlasCompiler.finite_matrix_atlas S halg hdense R hRr
  obtain ⟨F, AF, SF, hAF, hSF⟩ := FiniteCompilerField.exists_shared_field A hAalg seed hseed
  have hc (i : Fin t) := centers_lift F A AF hAF i
  have hd : ∀ i y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ ≤ (R : ℝ) →
      denominator (complexMatrix F (AF i)).val y ≠ 0 := by
    intro i y hy
    rw [hAF]
    exact hden i y (by linarith)
  have hp : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin n)) - tail F (centers F AF i)‖ ≤ (R : ℝ) / 16 →
      ∃ y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ ≤ (R : ℝ) ∧
        action (complexMatrix F (AF i)).val y = z := by
    intro i z hz
    rw [hc] at hz
    simpa only [hAF] using hpre i z hz
  have hn : ∀ x : State (ι := Fin n) F, ‖tail F x‖ ≤ (R : ℝ) →
      ∃ i, ‖tail F x - tail F (centers F AF i)‖ < 3 * (R : ℝ) / 64 := by
    intro x hx
    obtain ⟨i, hi⟩ := hnet (tail F x) hx
    exact ⟨i, by rw [hc]; exact hi⟩
  have hi : ∀ i z, ‖z‖ ≤ 3 * (R : ℝ) → ‖euclideanAction F (AF i) z‖ ≤ 3 * (R : ℝ) := by
    intro i z hz
    rw [euclideanAction_lift F A AF hAF]
    exact hinv i z hz
  have hl : ∀ i z, ‖z‖ ≤ 3 * (R : ℝ) → ∀ v, ‖v‖ ≤ 3 * (R : ℝ) →
      ‖euclideanAction F (AF i) z - euclideanAction F (AF i) v‖ ≤ (1 / 3 : ℝ) * ‖z - v‖ := by
    intro i z hz v hv
    simp only [euclideanAction_lift F A AF hAF]
    exact hlip i z hz v hv
  have hs (r : Fin u) : ‖tail F (SF r)‖ ≤ (R : ℝ) := by
    simpa only [tail, hSF] using hbounds r
  let f : Fin u → ℕ → List ℕ := fun r k =>
    ((ContractingLoopMachine.body F (centers F AF) (fun i => (AF i)⁻¹.val)
      ((R / 16)^2) fallback)^[k] ([], SF r)).1.reverse
  refine ⟨R, hR, t, A, f, hsource, hden, hinv, ?_, ?_⟩
  · intro r
    exact ContractingCompilerMachine.fp_compile F AF R hR fallback hd hp hn (SF r) (hs r)
  · intro r k
    have he := ContractingCompilerMachine.compile_error F AF R hR fallback hd hp hn hi hl (SF r) (hs r) k
    have hg : (fun i => euclideanAction F (AF i)) =
        (fun i (z : EuclideanSpace ℂ (Fin n)) => WithLp.toLp 2 (action (A i).val z.ofLp)) := by
      funext i z
      exact euclideanAction_lift F A AF hAF i z
    simpa only [hg, tail, hSF] using he

end AmplitudeNorm.DensityCompiler
