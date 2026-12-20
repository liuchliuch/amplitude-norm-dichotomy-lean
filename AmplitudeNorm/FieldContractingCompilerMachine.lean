import AmplitudeNorm.ContractingCompilerMachine

/-! Geometry restricted to actual number-field states. This refactors the
machine proof without asserting complex cover from a merely real atlas. -/
namespace AmplitudeNorm.FieldContractingCompilerMachine
open scoped MatrixGroups
open PlanarHom Complexity MachineComposition ListFlattenMachines
open ProjectiveWords ContractingWords BackwardWordAlgorithm ProjectiveWordSafety
open ContractingLoopMachine
variable (F : AlgebraicDataField) {n t : ℕ}

theorem loop_state_certificate
    (A : Fin t → GL (Option (Fin n)) F.fixedField) (R : ℚ) (hR : 0 < R) (fallback : Fin t)
    (hinverse : ∀ i (x : State (ι := Fin n) F),
      ‖tail F x - tail F (centers F A i)‖ ≤ (R : ℝ) / 16 →
      denominator (A i)⁻¹.val x ≠ 0 ∧
      ‖tail F (action (A i)⁻¹.val x)‖ ≤ (R : ℝ) ∧
      action (A i).val (action (A i)⁻¹.val x) = x)
    (hnet : ∀ x : State (ι := Fin n) F, ‖tail F x‖ ≤ (R : ℝ) →
      ∃ i, ‖tail F x - tail F (centers F A i)‖ < 3 * (R : ℝ) / 64)
    (seed : State (ι := Fin n) F) (hseed : ‖tail F seed‖ ≤ (R : ℝ)) (k : ℕ) :
    let out := (ContractingLoopMachine.body F (centers F A) (fun i => (A i)⁻¹.val)
      ((R / 16)^2) fallback)^[k] ([], seed)
    ∃ w : List (Fin t), w.length = k ∧ out.1 = w.map Fin.val ∧
      out.2 = word (fun i => action (A i)⁻¹.val) w seed ∧
      Safe (fun i => (A i)⁻¹.val) w seed ∧ ‖tail F out.2‖ ≤ (R : ℝ) ∧
      word (fun i => action (A i).val) w.reverse out.2 = seed := by
  induction k with
  | zero => exact ⟨[], rfl, rfl, rfl, trivial, hseed, rfl⟩
  | succ k ih =>
    obtain ⟨w, hw, ht, hs, hsafe, hb, hrec⟩ := ih
    let old := (ContractingLoopMachine.body F (centers F A) (fun i => (A i)⁻¹.val)
      ((R / 16)^2) fallback)^[k] ([], seed)
    obtain ⟨i, he, hc⟩ := ContractingStepMachine.step_geometric F (centers F A)
      (fun i => (A i)⁻¹.val) fallback old.2 R hR (hnet old.2 hb)
    have hc' : ‖tail F old.2 - tail F (centers F A i)‖ ≤ (R : ℝ) / 16 := hc
    obtain ⟨hn, hy, hforward⟩ := hinverse i old.2 hc'
    refine ⟨i :: w, by simp [hw], ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      change (ContractingStepMachine.step F (centers F A) (fun i => (A i)⁻¹.val)
        ((R / 16)^2) fallback (List.finRange t) old.2).1 :: old.1 = (i :: w).map Fin.val
      rw [he]
      exact congrArg (List.cons i.val) ht
    · rw [Function.iterate_succ_apply']
      change (ContractingStepMachine.step F (centers F A) (fun i => (A i)⁻¹.val)
        ((R / 16)^2) fallback (List.finRange t) old.2).2 = _
      rw [he]
      exact congrArg (action (A i)⁻¹.val) hs
    · exact ⟨hsafe, by simpa only [← hs] using hn⟩
    · rw [Function.iterate_succ_apply']
      change ‖tail F (ContractingStepMachine.step F (centers F A) (fun i => (A i)⁻¹.val)
        ((R / 16)^2) fallback (List.finRange t) old.2).2‖ ≤ (R : ℝ)
      rw [he]
      exact hy
    · rw [Function.iterate_succ_apply']
      change word (fun i => action (A i).val) (i :: w).reverse
        (ContractingStepMachine.step F (centers F A) (fun i => (A i)⁻¹.val)
          ((R / 16)^2) fallback (List.finRange t) old.2).2 = seed
      rw [he, List.reverse_cons]
      have happ (u v : List (Fin t)) (z : State (ι := Fin n) F) :
          word (fun i => action (A i).val) (u ++ v) z =
            word (fun i => action (A i).val) u (word (fun i => action (A i).val) v z) := by
        induction u with
        | nil => rfl
        | cons j u ih => simp [word, ih]
      rw [happ]
      simp only [word, hforward]
      exact hrec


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
    (hinverse : ∀ i (x : State (ι := Fin n) F),
      ‖tail F x - tail F (centers F A i)‖ ≤ (R : ℝ) / 16 →
      denominator (A i)⁻¹.val x ≠ 0 ∧
      ‖tail F (action (A i)⁻¹.val x)‖ ≤ (R : ℝ) ∧
      action (A i).val (action (A i)⁻¹.val x) = x)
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
  obtain ⟨w, hw, ht, hs, hsafe, _⟩ := loop_state_certificate F A R hR fallback hinverse hnet seed hseed k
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
    (hinverse : ∀ i (x : State (ι := Fin n) F),
      ‖tail F x - tail F (centers F A i)‖ ≤ (R : ℝ) / 16 →
      denominator (A i)⁻¹.val x ≠ 0 ∧
      ‖tail F (action (A i)⁻¹.val x)‖ ≤ (R : ℝ) ∧
      action (A i).val (action (A i)⁻¹.val x) = x)
    (hnet : ∀ x : State (ι := Fin n) F, ‖tail F x‖ ≤ (R : ℝ) →
      ∃ i, ‖tail F x - tail F (centers F A i)‖ < 3 * (R : ℝ) / 64)
    (seed : State (ι := Fin n) F) (hseed : ‖tail F seed‖ ≤ (R : ℝ)) :
    FP BitEncoding.unaryNat BitEncoding.nat.list (fun k =>
      ((body F (centers F A) (fun i => (A i)⁻¹.val)
        ((R / 16)^2) fallback)^[k] ([], seed)).1.reverse) := by
  obtain ⟨p, hp⟩ := loop_polynomial_size F A R hR fallback hinverse hnet seed hseed
  obtain ⟨bodyMachine⟩ := fp_body F (centers F A) (fun i => (A i)⁻¹.val) ((R / 16)^2) fallback
  let machine := BoundedIterationMachine.fromSeedComputer (loopEncoding F)
    (body F (centers F A) (fun i => (A i)⁻¹.val) ((R / 16)^2) fallback) ([], seed)
    bodyMachine p (fun k i hi => (hp i).trans (natPolynomial_monotone p hi))
  have hf : FP BitEncoding.unaryNat (loopEncoding F) (fun k =>
      (body F (centers F A) (fun i => (A i)⁻¹.val) ((R / 16)^2) fallback)^[k] ([], seed)) := ⟨machine⟩
  exact hf.comp (fp_finish F)


/-- Error proof on the real geometric state space, while the actual numerical
machine still runs on exact shared-field coordinates and rational tests. -/
theorem compile_error {E : Type*} [SeminormedAddCommGroup E]
    (A : Fin t → GL (Option (Fin n)) F.fixedField) (R : ℚ) (hR : 0 < R) (fallback : Fin t)
    (hinverse : ∀ i (x : State (ι := Fin n) F),
      ‖tail F x - tail F (centers F A i)‖ ≤ (R : ℝ) / 16 →
      denominator (A i)⁻¹.val x ≠ 0 ∧
      ‖tail F (action (A i)⁻¹.val x)‖ ≤ (R : ℝ) ∧
      action (A i).val (action (A i)⁻¹.val x) = x)
    (hnet : ∀ x : State (ι := Fin n) F, ‖tail F x‖ ≤ (R : ℝ) →
      ∃ i, ‖tail F x - tail F (centers F A i)‖ < 3 * (R : ℝ) / 64)
    (view : State (ι := Fin n) F → E) (g : Fin t → E → E)
    (hview : ∀ x, ‖view x‖ = ‖tail F x‖)
    (hmap : ∀ i x, view (action (A i).val x) = g i (view x))
    (hinv : ∀ i z, ‖z‖ ≤ 3 * (R : ℝ) → ‖g i z‖ ≤ 3 * (R : ℝ))
    (hlip : ∀ i z, ‖z‖ ≤ 3 * (R : ℝ) → ∀ u, ‖u‖ ≤ 3 * (R : ℝ) →
      ‖g i z - g i u‖ ≤ (1 / 3 : ℝ) * ‖z - u‖)
    (seed : State (ι := Fin n) F) (hseed : ‖tail F seed‖ ≤ (R : ℝ)) (k : ℕ) :
    ∃ w : List (Fin t),
      ((body F (centers F A) (fun i => (A i)⁻¹.val) ((R / 16)^2) fallback)^[k]
        ([], seed)).1.reverse = w.map Fin.val ∧ w.length = k ∧
      ‖word g w 0 - view seed‖ ≤ (R : ℝ) * (1 / 3 : ℝ)^k := by
  obtain ⟨w, hw, ht, _, _, hy, hrec⟩ :=
    loop_state_certificate F A R hR fallback hinverse hnet seed hseed k
  refine ⟨w.reverse, by rw [ht, List.map_reverse], by simpa using hw, ?_⟩
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hvw : ∀ (v : List (Fin t)) x,
      view (word (fun i => action (A i).val) v x) = word g v (view x) := by
    intro v x
    induction v with
    | nil => rfl
    | cons i v ih => simp only [word, hmap, ih]
  have hre := congrArg view hrec
  rw [hvw] at hre
  rw [← hre]
  have hzero : (0 : E) ∈ {z | ‖z‖ ≤ 3 * (R : ℝ)} := by simp; positivity
  have hy' : view ((body F (centers F A) (fun i => (A i)⁻¹.val) ((R / 16)^2) fallback)^[k]
      ([], seed)).2 ∈ {z | ‖z‖ ≤ 3 * (R : ℝ)} := by
    change ‖view _‖ ≤ _
    rw [hview]
    linarith
  have hc := word_contracts (B' := {z : E | ‖z‖ ≤ 3 * (R : ℝ)}) hinv hlip w.reverse hzero hy'
  simp only [List.length_reverse, hw, zero_sub, norm_neg, hview] at hc
  have hm := mul_le_mul_of_nonneg_left hy (show 0 ≤ (1 / 3 : ℝ)^k by positivity)
  exact hc.trans (by nlinarith [hm])

end AmplitudeNorm.FieldContractingCompilerMachine
