import AmplitudeNorm.RealMatrixAtlasCompiler
import AmplitudeNorm.RealCompilerGeometry

/-! Real projective density to the actual rational-test compiler. Geometry is
restricted to real vectors, without asserting complex cover. -/
namespace AmplitudeNorm.RealDensityCompiler
open scoped MatrixGroups
open ProjectiveWords BackwardWordAlgorithm

theorem rational_target_radius {n u : ℕ} (seed : Fin u → Fin n → ℝ) :
    ∃ R : ℚ, 0 < R ∧ ∀ r, ‖(WithLp.toLp 2 (seed r) : EuclideanSpace ℝ (Fin n))‖ ≤ (R : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ r, ‖(WithLp.toLp 2 (seed r) : EuclideanSpace ℝ (Fin n))‖)
  refine ⟨(N : ℚ) + 1, by positivity, ?_⟩
  intro r
  have hr : ‖(WithLp.toLp 2 (seed r) : EuclideanSpace ℝ (Fin n))‖ ≤
      ∑ j, ‖(WithLp.toLp 2 (seed j) : EuclideanSpace ℝ (Fin n))‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (WithLp.toLp 2 (seed j) : EuclideanSpace ℝ (Fin n))) (Finset.mem_univ r)
  push_cast
  linarith
theorem from_projective_SL {n u : ℕ}
    (S : Set (GL (Option (Fin n)) ℝ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin n)) ℝ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (seed : Fin u → Fin n → ℝ) (hseed : ∀ r j, IsAlgebraic ℚ (seed r j)) :
    ∃ R : ℚ, 0 < R ∧ ∃ t : ℕ, ∃ A : Fin t → GL (Option (Fin n)) ℝ,
      ∃ f : Fin u → ℕ → List ℕ,
      (∀ i, ∃ B ∈ S, ∃ c : ℝ, c ≠ 0 ∧ IsAlgebraic ℚ c ∧ c • B.val = (A i).val) ∧
      (∀ r, PlanarHom.Complexity.FP PlanarHom.Complexity.BitEncoding.unaryNat
        PlanarHom.Complexity.BitEncoding.nat.list (f r)) ∧
      (∀ r k, ∃ w : List (Fin t), f r k = w.map Fin.val ∧ w.length = k ∧
        ‖ContractingWords.word (fun i (z : EuclideanSpace ℝ (Fin n)) =>
            WithLp.toLp 2 (action (A i).val z.ofLp)) w 0 -
          WithLp.toLp 2 (seed r)‖ ≤ (R : ℝ) * (1 / 3 : ℝ)^k) := by
  obtain ⟨R, hR, hbounds⟩ := rational_target_radius seed
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨t, A, fallback, hsource, hAalg, hnet, hpre, hden, hinv, hlip⟩ :=
    RealMatrixAtlasCompiler.finite_matrix_atlas S halg hdense R hRr
  obtain ⟨F, e, he, AF, SF, hAF, hSF⟩ :=
    RealCompilerField.exists_shared_field A hAalg seed hseed
  have hm (i : Fin t) : (AF i).val.map e = (A i).val := congrArg Units.val (hAF i)
  have hc (i : Fin t) : RealCompilerField.realTail e (centers F AF i) =
      WithLp.toLp 2 (action (A i).val 0) := by
    have h := RealCompilerGeometry.action_map F e (AF i).val 0
    simp only [hm, Pi.zero_apply, map_zero] at h
    exact congrArg (WithLp.toLp 2) h.symm
  have hd : ∀ i y, ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ≤ (R : ℝ) →
      denominator ((AF i).val.map e) y ≠ 0 := by
    intro i y hy
    rw [hm]
    exact hden i y (by linarith)
  have hp : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) -
      WithLp.toLp 2 (action ((AF i).val.map e) 0)‖ ≤ (R : ℝ) / 16 →
      ∃ y, ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ≤ (R : ℝ) ∧
        action ((AF i).val.map e) y = z := by
    simpa only [hm] using hpre
  have hsaf := RealCompilerGeometry.inverse_safe F e he AF R hd hp
  have hn : ∀ x : State (ι := Fin n) F, ‖tail F x‖ ≤ (R : ℝ) →
      ∃ i, ‖tail F x - tail F (centers F AF i)‖ < 3 * (R : ℝ) / 64 := by
    intro x hx
    obtain ⟨i, hi⟩ := hnet (RealCompilerField.realTail e x)
      (by rw [RealCompilerField.realTail_norm F e he]; exact hx)
    refine ⟨i, ?_⟩
    rw [RealCompilerGeometry.tail_sub_norm F e he]
    change ‖RealCompilerField.realTail e x - RealCompilerField.realTail e (centers F AF i)‖ < _
    rw [hc]
    exact hi
  have hs (r : Fin u) : ‖tail F (SF r)‖ ≤ (R : ℝ) := by
    rw [RealCompilerField.tail_norm_eq F e he]
    simpa only [hSF] using hbounds r
  have hmap : ∀ i x, RealCompilerField.realTail e (action (AF i).val x) =
      WithLp.toLp 2 (action (A i).val (RealCompilerField.realTail e x).ofLp) := by
    intro i x
    rw [RealCompilerField.realTail_action]
    change WithLp.toLp 2 (action ((AF i).val.map e) _) = _
    rw [hm]
  let f : Fin u → ℕ → List ℕ := fun r k =>
    ((ContractingLoopMachine.body F (centers F AF) (fun i => (AF i)⁻¹.val)
      ((R / 16)^2) fallback)^[k] ([], SF r)).1.reverse
  refine ⟨R, hR, t, A, f, hsource, ?_, ?_⟩
  · intro r
    exact FieldContractingCompilerMachine.fp_compile F AF R hR fallback hsaf hn (SF r) (hs r)
  · intro r k
    have hh := FieldContractingCompilerMachine.compile_error F AF R hR fallback hsaf hn
      (RealCompilerField.realTail e) (fun i z => WithLp.toLp 2 (action (A i).val z.ofLp))
      (RealCompilerField.realTail_norm F e he) hmap hinv hlip (SF r) (hs r) k
    have hv : RealCompilerField.realTail e (SF r) = WithLp.toLp 2 (seed r) := by
      apply PiLp.ext
      intro j
      exact hSF r j
    rw [hv] at hh
    exact hh

theorem from_projective_SL_with_atlas {n u : ℕ}
    (S : Set (GL (Option (Fin n)) ℝ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin n)) ℝ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (seed : Fin u → Fin n → ℝ) (hseed : ∀ r j, IsAlgebraic ℚ (seed r j)) :
    ∃ R : ℚ, 0 < R ∧ ∃ t : ℕ, ∃ A : Fin t → GL (Option (Fin n)) ℝ,
      ∃ f : Fin u → ℕ → List ℕ,
      (∀ i, ∃ B ∈ S, ∃ c : ℝ, c ≠ 0 ∧ IsAlgebraic ℚ c ∧ c • B.val = (A i).val) ∧
      (∀ i y, ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ≤ 3 * (R : ℝ) →
        denominator (A i).val y ≠ 0) ∧
      (∀ i (z : EuclideanSpace ℝ (Fin n)), ‖z‖ ≤ 3 * (R : ℝ) →
        ‖(WithLp.toLp 2 (action (A i).val z.ofLp) : EuclideanSpace ℝ (Fin n))‖ ≤ 3 * (R : ℝ)) ∧
      (∀ r, PlanarHom.Complexity.FP PlanarHom.Complexity.BitEncoding.unaryNat
        PlanarHom.Complexity.BitEncoding.nat.list (f r)) ∧
      (∀ r k, ∃ w : List (Fin t), f r k = w.map Fin.val ∧ w.length = k ∧
        ‖ContractingWords.word (fun i (z : EuclideanSpace ℝ (Fin n)) =>
            WithLp.toLp 2 (action (A i).val z.ofLp)) w 0 -
          WithLp.toLp 2 (seed r)‖ ≤ (R : ℝ) * (1 / 3 : ℝ)^k) := by
  obtain ⟨R, hR, hbounds⟩ := rational_target_radius seed
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨t, A, fallback, hsource, hAalg, hnet, hpre, hden, hinv, hlip⟩ :=
    RealMatrixAtlasCompiler.finite_matrix_atlas S halg hdense R hRr
  obtain ⟨F, e, he, AF, SF, hAF, hSF⟩ :=
    RealCompilerField.exists_shared_field A hAalg seed hseed
  have hm (i : Fin t) : (AF i).val.map e = (A i).val := congrArg Units.val (hAF i)
  have hc (i : Fin t) : RealCompilerField.realTail e (centers F AF i) =
      WithLp.toLp 2 (action (A i).val 0) := by
    have h := RealCompilerGeometry.action_map F e (AF i).val 0
    simp only [hm, Pi.zero_apply, map_zero] at h
    exact congrArg (WithLp.toLp 2) h.symm
  have hd : ∀ i y, ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ≤ (R : ℝ) →
      denominator ((AF i).val.map e) y ≠ 0 := by
    intro i y hy
    rw [hm]
    exact hden i y (by linarith)
  have hp : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) -
      WithLp.toLp 2 (action ((AF i).val.map e) 0)‖ ≤ (R : ℝ) / 16 →
      ∃ y, ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ≤ (R : ℝ) ∧
        action ((AF i).val.map e) y = z := by
    simpa only [hm] using hpre
  have hsaf := RealCompilerGeometry.inverse_safe F e he AF R hd hp
  have hn : ∀ x : State (ι := Fin n) F, ‖tail F x‖ ≤ (R : ℝ) →
      ∃ i, ‖tail F x - tail F (centers F AF i)‖ < 3 * (R : ℝ) / 64 := by
    intro x hx
    obtain ⟨i, hi⟩ := hnet (RealCompilerField.realTail e x)
      (by rw [RealCompilerField.realTail_norm F e he]; exact hx)
    refine ⟨i, ?_⟩
    rw [RealCompilerGeometry.tail_sub_norm F e he]
    change ‖RealCompilerField.realTail e x - RealCompilerField.realTail e (centers F AF i)‖ < _
    rw [hc]
    exact hi
  have hs (r : Fin u) : ‖tail F (SF r)‖ ≤ (R : ℝ) := by
    rw [RealCompilerField.tail_norm_eq F e he]
    simpa only [hSF] using hbounds r
  have hmap : ∀ i x, RealCompilerField.realTail e (action (AF i).val x) =
      WithLp.toLp 2 (action (A i).val (RealCompilerField.realTail e x).ofLp) := by
    intro i x
    rw [RealCompilerField.realTail_action]
    change WithLp.toLp 2 (action ((AF i).val.map e) _) = _
    rw [hm]
  let f : Fin u → ℕ → List ℕ := fun r k =>
    ((ContractingLoopMachine.body F (centers F AF) (fun i => (AF i)⁻¹.val)
      ((R / 16)^2) fallback)^[k] ([], SF r)).1.reverse
  refine ⟨R, hR, t, A, f, hsource, hden, hinv, ?_, ?_⟩
  · intro r
    exact FieldContractingCompilerMachine.fp_compile F AF R hR fallback hsaf hn (SF r) (hs r)
  · intro r k
    have hh := FieldContractingCompilerMachine.compile_error F AF R hR fallback hsaf hn
      (RealCompilerField.realTail e) (fun i z => WithLp.toLp 2 (action (A i).val z.ofLp))
      (RealCompilerField.realTail_norm F e he) hmap hinv hlip (SF r) (hs r) k
    have hv : RealCompilerField.realTail e (SF r) = WithLp.toLp 2 (seed r) := by
      apply PiLp.ext
      intro j
      exact hSF r j
    rw [hv] at hh
    exact hh

end AmplitudeNorm.RealDensityCompiler
