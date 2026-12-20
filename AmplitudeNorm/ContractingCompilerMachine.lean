import AmplitudeNorm.ContractingLoopCorrectness
import AmplitudeNorm.BackwardStateHeight
import PlanarHom.ListFlattenMachines

/-! Polynomial-time iteration of the actual contracting-state compiler step.
Reachable state sizes are derived from fixed matrix-word coordinate bounds.
The geometric hypotheses are atlas properties proved by the preceding selection
modules, not hypotheses asserting computability or polynomial running time. -/
noncomputable section
namespace AmplitudeNorm.ContractingCompilerMachine
open scoped MatrixGroups
open PlanarHom Complexity MachineComposition ListFlattenMachines
open ProjectiveWords ContractingWords BackwardWordAlgorithm ProjectiveWordSafety
open ContractingLoopMachine ContractingLoopCorrectness
variable (F : AlgebraicDataField) {n t : ℕ}

private theorem list_code_bound (M : ℕ) (w : List ℕ)
    (h : ∀ a ∈ w, (BitEncoding.nat.encode a).length ≤ M) :
    (BitEncoding.nat.list.encode w).length ≤ 3 * (2 * M + 1) * w.length + 1 := by
  apply (word_length_le_payload BitEncoding.nat w).trans
  have hs : (w.map (fun a => (BitEncoding.nat.encode a).length)).sum ≤ M * w.length := by
    induction w with
    | nil => simp
    | cons a w ih =>
      have ha := h a (by simp)
      have ht := ih (fun b hb => h b (by simp [hb]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith
  rw [payloadSize_eq]
  nlinarith

theorem loop_polynomial_size
    (A : Fin t → GL (Option (Fin n)) F.fixedField) (R : ℚ) (hR : 0 < R) (fallback : Fin t)
    (hden : ∀ i y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ ≤ (R : ℝ) →
      denominator (complexMatrix F (A i)).val y ≠ 0)
    (hpre : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin n)) - tail F (centers F A i)‖ ≤ (R : ℝ) / 16 →
      ∃ y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ ≤ (R : ℝ) ∧
        action (complexMatrix F (A i)).val y = z)
    (hnet : ∀ x : State (ι := Fin n) F, ‖tail F x‖ ≤ (R : ℝ) →
      ∃ i, ‖tail F x - tail F (centers F A i)‖ < 3 * (R : ℝ) / 64)
    (seed : State (ι := Fin n) F) (hseed : ‖tail F seed‖ ≤ (R : ℝ)) :
    ∃ p : Polynomial ℕ, ∀ k,
      ((loopEncoding F).encode ((body F (centers F A) (fun i => (A i)⁻¹.val)
        ((R / 16)^2) fallback)^[k] ([], seed))).length ≤ p.eval k := by
  obtain ⟨p, hp⟩ := F.option_matrixWord_projective_height n
    (fun i => (A i)⁻¹.val) (fun _ : Unit => chart seed)
  let M := Finset.univ.sup (fun i : Fin t => (BitEncoding.nat.encode i.val).length)
  refine ⟨Polynomial.C (6 * (2 * M + 1)) * Polynomial.X + p + Polynomial.C 3, ?_⟩
  intro k
  obtain ⟨w, hw, ht, hs, hsafe, _⟩ := loop_state_certificate F A R hR fallback hden hpre hnet seed hseed k
  have hratio := hp w ()
  have he : word (fun i => action (A i)⁻¹.val) w seed =
      fun i => (matrixWord (fun j => (A j)⁻¹.val) w).mulVec (chart seed) (some i) /
        (matrixWord (fun j => (A j)⁻¹.val) w).mulVec (chart seed) none :=
    funext (safe_word_ratio _ w seed hsafe)
  rw [← he, ← hs, hw] at hratio
  have hl := list_code_bound M (w.map Fin.val) (by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact Finset.le_sup (f := fun i : Fin t => (BitEncoding.nat.encode i.val).length) (Finset.mem_univ i))
  simp only [List.length_map, hw] at hl
  change ((BitEncoding.nat.list.prod (F.fieldEncoding.vector n)).encode _).length ≤ _
  rw [BitEncoding.prod_length, ht]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  nlinarith

/-- Actual unary-depth TM2 compiler, with no assumed state-size or FP bound. -/
theorem fp_compile
    (A : Fin t → GL (Option (Fin n)) F.fixedField) (R : ℚ) (hR : 0 < R) (fallback : Fin t)
    (hden : ∀ i y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ ≤ (R : ℝ) →
      denominator (complexMatrix F (A i)).val y ≠ 0)
    (hpre : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin n)) - tail F (centers F A i)‖ ≤ (R : ℝ) / 16 →
      ∃ y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ ≤ (R : ℝ) ∧
        action (complexMatrix F (A i)).val y = z)
    (hnet : ∀ x : State (ι := Fin n) F, ‖tail F x‖ ≤ (R : ℝ) →
      ∃ i, ‖tail F x - tail F (centers F A i)‖ < 3 * (R : ℝ) / 64)
    (seed : State (ι := Fin n) F) (hseed : ‖tail F seed‖ ≤ (R : ℝ)) :
    FP BitEncoding.unaryNat BitEncoding.nat.list (fun k =>
      ((body F (centers F A) (fun i => (A i)⁻¹.val)
        ((R / 16)^2) fallback)^[k] ([], seed)).1.reverse) := by
  obtain ⟨p, hp⟩ := loop_polynomial_size F A R hR fallback hden hpre hnet seed hseed
  obtain ⟨bodyMachine⟩ := fp_body F (centers F A) (fun i => (A i)⁻¹.val) ((R / 16)^2) fallback
  let machine := BoundedIterationMachine.fromSeedComputer (loopEncoding F)
    (body F (centers F A) (fun i => (A i)⁻¹.val) ((R / 16)^2) fallback) ([], seed)
    bodyMachine p (fun k i hi => (hp i).trans (natPolynomial_monotone p hi))
  have hf : FP BitEncoding.unaryNat (loopEncoding F) (fun k =>
      (body F (centers F A) (fun i => (A i)⁻¹.val) ((R / 16)^2) fallback)^[k] ([], seed)) := ⟨machine⟩
  exact hf.comp (fp_finish F)

theorem compile_error
    (A : Fin t → GL (Option (Fin n)) F.fixedField) (R : ℚ) (hR : 0 < R) (fallback : Fin t)
    (hden : ∀ i y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ ≤ (R : ℝ) →
      denominator (complexMatrix F (A i)).val y ≠ 0)
    (hpre : ∀ i z, ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin n)) - tail F (centers F A i)‖ ≤ (R : ℝ) / 16 →
      ∃ y, ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ ≤ (R : ℝ) ∧
        action (complexMatrix F (A i)).val y = z)
    (hnet : ∀ x : State (ι := Fin n) F, ‖tail F x‖ ≤ (R : ℝ) →
      ∃ i, ‖tail F x - tail F (centers F A i)‖ < 3 * (R : ℝ) / 64)
    (hinv : ∀ i z, ‖z‖ ≤ 3 * (R : ℝ) → ‖euclideanAction F (A i) z‖ ≤ 3 * (R : ℝ))
    (hlip : ∀ i z, ‖z‖ ≤ 3 * (R : ℝ) → ∀ u, ‖u‖ ≤ 3 * (R : ℝ) →
      ‖euclideanAction F (A i) z - euclideanAction F (A i) u‖ ≤ (1 / 3 : ℝ) * ‖z - u‖)
    (seed : State (ι := Fin n) F) (hseed : ‖tail F seed‖ ≤ (R : ℝ)) (k : ℕ) :
    ∃ w : List (Fin t),
      ((body F (centers F A) (fun i => (A i)⁻¹.val) ((R / 16)^2) fallback)^[k]
        ([], seed)).1.reverse = w.map Fin.val ∧ w.length = k ∧
      ‖word (fun i => euclideanAction F (A i)) w 0 - tail F seed‖ ≤
        (R : ℝ) * (1 / 3 : ℝ)^k := by
  obtain ⟨w, hw, ht, _, _, hy, hrec⟩ :=
    loop_state_certificate F A R hR fallback hden hpre hnet seed hseed k
  refine ⟨w.reverse, by rw [ht, List.map_reverse], by simpa using hw, ?_⟩
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hre := congrArg (tail F) hrec
  rw [tail_word] at hre
  rw [← hre]
  have hzero : (0 : EuclideanSpace ℂ (Fin n)) ∈ {z | ‖z‖ ≤ 3 * (R : ℝ)} := by simp; positivity
  have hy' : tail F ((body F (centers F A) (fun i => (A i)⁻¹.val) ((R / 16)^2) fallback)^[k]
      ([], seed)).2 ∈ {z | ‖z‖ ≤ 3 * (R : ℝ)} := by dsimp; linarith
  have hc := word_contracts (B' := {z : EuclideanSpace ℂ (Fin n) | ‖z‖ ≤ 3 * (R : ℝ)})
    hinv hlip w.reverse hzero hy'
  simp only [List.length_reverse, hw, zero_sub, norm_neg] at hc
  have hm := mul_le_mul_of_nonneg_left hy (show 0 ≤ (1 / 3 : ℝ)^k by positivity)
  exact hc.trans (by nlinarith [hm])

end AmplitudeNorm.ContractingCompilerMachine
