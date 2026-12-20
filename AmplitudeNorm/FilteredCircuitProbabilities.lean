import AmplitudeNorm.CircuitUnitarity
import AmplitudeNorm.GadgetComposition
import AmplitudeNorm.GadgetBoundaries
import AmplitudeNorm.ConditionalDistributionRigidity

/-! Actual circuit output probabilities and filtered postselection identities.
No inverse, formal sum, or trace is introduced as a physical gate constructor. -/
namespace AmplitudeNorm.FilteredCircuitProbabilities
open CircuitUnitarity ConditionalDistributionRigidity
open scoped BigOperators

/-- Each actual unitary circuit column defines a normalized output probability law. -/
noncomputable def circuitLaw {G : Library} {n : ℕ} (C : Circuit G n) (x : Bits n) :
    FiniteLaw (Bits n) where
  weight y := Complex.normSq (C.eval y x)
  nonneg y := Complex.normSq_nonneg _
  total := by
    have h := congrArg (fun M : QMatrix n => (M x x).re) (circuit_left_unitary C)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.normSq_apply,
      Complex.mul_re, Complex.conj_re, Complex.conj_im] using h

/-- A weighted computational filter sandwiched by a circuit and its adjoint has
exactly the expected weighted output probability on its diagonal. -/
theorem sandwich_diagonal {G : Library} {n : ℕ} (C : Circuit G n)
    (w : Bits n → ℝ) (x : Bits n) :
    (C.eval.conjTranspose * Matrix.diagonal (fun y => (w y : ℂ)) * C.eval) x x =
      ((∑ y, w y * (circuitLaw C x).weight y : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    circuitLaw, Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro y hy
  calc
    _ = (w y : ℂ) * (star (C.eval y x) * C.eval y x) := by ring
    _ = _ := congrArg (fun z : ℂ => (w y : ℂ) * z)
      (Complex.normSq_eq_conj_mul_self (z := C.eval y x)).symm


/-- Pinning an event and applying diag(1,r^k) on one output bit yields precisely
a+b*r^k, with a,b genuine finite output probabilities. -/
theorem event_filter_sandwich {G : Library} {n : ℕ} (C : Circuit G n)
    (E : Finset (Bits n)) (j : Fin n) (r : ℝ) (k : ℕ) (x : Bits n) :
    (C.eval.conjTranspose * Matrix.diagonal (fun y =>
      ((if y ∈ E then (if y j then r ^ k else 1) else 0 : ℝ) : ℂ)) * C.eval) x x =
      (((circuitLaw C x).mass (E.filter (fun y => y j = false)) +
        (circuitLaw C x).mass (E.filter (fun y => y j = true)) * r ^ k : ℝ) : ℂ) := by
  rw [sandwich_diagonal]
  congr 1
  simp only [FiniteLaw.mass, Finset.sum_filter, Finset.sum_mul, ← Finset.sum_add_distrib]
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases he : y ∈ E <;> cases hj : y j <;> simp [he, hj, mul_comm]

/-- The actual final-boundary postselection event of a physical gadget. -/
noncomputable def outputEvent {G : Library} {m n : ℕ} (T : Gadget G m n) : Finset (Bits T.width) :=
  Finset.univ.filter (fun y => SameOutside T.outputPorts y T.finalBits)

/-- Physical postselection success is the squared norm of the selected gadget column. -/
theorem outputEvent_mass {G : Library} {m n : ℕ} (T : Gadget G m n) (x : Bits m) :
    (circuitLaw T.circuit (fillPorts T.inputPorts T.initialBits x)).mass (outputEvent T) =
      ∑ y : Bits n, Complex.normSq (T.matrix y x) := by
  classical
  unfold FiniteLaw.mass outputEvent
  apply Finset.sum_bij' (fun y _ => y ∘ T.outputPorts)
    (fun a _ => fillPorts T.outputPorts T.finalBits a)
  · intro y hy; exact Finset.mem_univ _
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun i hi => fillPorts_off_port _ _ _ i hi
  · intro y hy
    exact fill_recover _ _ _ (Finset.mem_filter.mp hy).2
  · intro a ha
    exact fill_comp _ _ _
  · intro y hy
    change Complex.normSq (T.circuit.eval y _) = Complex.normSq (T.circuit.eval
      (fillPorts T.outputPorts T.finalBits (y ∘ T.outputPorts)) _)
    rw [fill_recover _ _ _ (Finset.mem_filter.mp hy).2]

/-- Full input/output boundaries turn an actual circuit into an actual gadget. -/
def circuitGadget {G : Library} {n : ℕ} (C : Circuit G n) : Gadget G n n where
  width := n
  circuit := C
  inputPorts := Function.Embedding.refl _
  outputPorts := Function.Embedding.refl _
  initialBits := fun _ => false
  finalBits := fun _ => false

@[simp] theorem circuitGadget_matrix {G : Library} {n : ℕ} (C : Circuit G n) :
    (circuitGadget C).matrix = C.eval := by
  ext y x
  change C.eval (fillPorts _ _ y) (fillPorts _ _ x) = C.eval y x
  have hf (v : Bits n) : fillPorts (Function.Embedding.refl (Fin n)) (fun _ => false) v = v := by
    funext i
    exact fillPorts_on_port _ _ _ i
  change C.eval (fillPorts (Function.Embedding.refl (Fin n)) (fun _ => false) y)
    (fillPorts (Function.Embedding.refl (Fin n)) (fun _ => false) x) = _
  rw [hf, hf]

/-- Restricting physical boundary ports does not add any gates. -/
noncomputable def restrictUnary {G : Library} {n : ℕ} (T : Gadget G n n)
    (p : Fin 1 ↪ Fin n) (base : Bits n) : Gadget G 1 1 where
  width := T.width
  circuit := T.circuit
  inputPorts := p.trans T.inputPorts
  outputPorts := p.trans T.outputPorts
  initialBits := fillPorts T.inputPorts T.initialBits base
  finalBits := fillPorts T.outputPorts T.finalBits base

@[simp] theorem restrictUnary_matrix {G : Library} {n : ℕ} (T : Gadget G n n)
    (p : Fin 1 ↪ Fin n) (base : Bits n) (y x : Bits 1) :
    (restrictUnary T p base).matrix y x = T.matrix (fillPorts p base y) (fillPorts p base x) := by
  unfold restrictUnary Gadget.matrix
  rw [GadgetComposition.fill_nested, GadgetComposition.fill_nested]

/-- A sandwich is compiled by actual sequential composition. The backward circuit
is explicit; its adjoint semantics will be proved separately, never treated as a gate. -/
noncomputable def sandwichGadget {G : Library} {n : ℕ}
    (C B : Circuit G n) (F : Gadget G n n) : Gadget G n n :=
  GadgetComposition.compose (GadgetComposition.compose (circuitGadget C) F) (circuitGadget B)

@[simp] theorem sandwichGadget_matrix {G : Library} {n : ℕ}
    (C B : Circuit G n) (F : Gadget G n n) :
    (sandwichGadget C B F).matrix = B.eval * F.matrix * C.eval := by
  simp [sandwichGadget, GadgetComposition.compose_matrix, Matrix.mul_assoc]

/-- Sparse physical unary columns with nonzero diagonal entries are actually diagonal. -/
theorem unary_eq_diagonal {G : Library} (hG : ¬ G.HasForwardCoherence)
    (T : Gadget G 1 1) (d : Bits 1 → ℂ) (hd : ∀ x, d x ≠ 0)
    (he : ∀ x, T.matrix x x = d x) : T.matrix = Matrix.diagonal d := by
  ext y x
  by_cases hyx : y = x
  · subst y
    simpa using he x
  · simp only [Matrix.diagonal_apply, if_neg hyx]
    have hx : x = fun _ => x 0 := by funext i; exact congrArg x (Subsingleton.elim i 0)
    have hy : y = fun _ => y 0 := by funext i; exact congrArg y (Subsingleton.elim i 0)
    have hxx : T.matrix x x ≠ 0 := by rw [he]; exact hd x
    have hcol := T.unary_column_zero hG x
    cases ex : x 0 <;> cases ey : y 0 <;>
      simp only [ex] at hx <;> simp only [ey] at hy
    · exact (hyx (by rw [hy, hx])).elim
    · rcases hcol with hz | hz
      · exact (hxx (by simpa only [hx, ex] using hz)).elim
      · simpa only [hy, ey] using hz
    · rcases hcol with hz | hz
      · simpa only [hy, ey] using hz
      · exact (hxx (by simpa only [hx, ex] using hz)).elim
    · exact (hyx (by rw [hy, hx])).elim

/-- A ratio witnessed by one actual positive-diagonal-up-to-scalar unary gadget. -/
def PositiveUnaryRatio (G : Library) (u : ℝˣ) : Prop :=
  ∃ T : Gadget G 1 1, ∃ c : ℂ, ∃ a b : ℝ,
    c ≠ 0 ∧ 0 < a ∧ 0 < b ∧
    T.matrix = c • Matrix.diagonal (fun x : Bits 1 => ((if x 0 then b else a : ℝ) : ℂ)) ∧
    (u : ℝ) = a / b

/-- The subgroup generated by actual positive unary ratios. Exact physical inverse
availability is not asserted by this definition. -/
def positiveRatioGroup (G : Library) : Subgroup ℝˣ := Subgroup.closure {u | PositiveUnaryRatio G u}

/-- No coherence converts the two positive sandwich diagonal entries into a
witnessed actual ratio, without requiring a determinant or monomiality premise. -/
theorem ratio_of_actual_unary_diagonal {G : Library} (hG : ¬ G.HasForwardCoherence)
    (T : Gadget G 1 1) {c : ℂ} (hc : c ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : ∀ x : Bits 1, T.matrix x x = c * ((if x 0 then b else a : ℝ) : ℂ)) :
    ∃ u ∈ positiveRatioGroup G, (u : ℝ) = a / b := by
  let u : ℝˣ := Units.mk0 (a / b) (ne_of_gt (div_pos ha hb))
  refine ⟨u, Subgroup.subset_closure ?_, rfl⟩
  refine ⟨T, c, a, b, hc, ha, hb, ?_, rfl⟩
  rw [unary_eq_diagonal hG T _ (fun x => ?_) he]
  · ext y x
    simp [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  · apply mul_ne_zero hc
    cases hx : x 0 <;> simp only [hx, Bool.false_eq_true, ↓reduceIte] <;>
      exact_mod_cast (ne_of_gt (by assumption : (0 : ℝ) < _))

theorem event_bit_split {n : ℕ} (μ : FiniteLaw (Bits n)) (E : Finset (Bits n)) (j : Fin n) :
    μ.mass (E.filter (fun y => y j = false)) + μ.mass (E.filter (fun y => y j = true)) = μ.mass E := by
  simp only [FiniteLaw.mass, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  cases h : y j <;> simp [h]

/-- The compiled sandwich yields an actual positive unary ratio in the generated
physical ratio subgroup. Every component is an actual gadget/circuit; normalization
scalars are preserved, and the exact backward realization is explicit. -/
theorem filtered_sandwich_ratio_mem {G : Library} (hG : ¬ G.HasForwardCoherence)
    {n : ℕ} (C B : Circuit G n) (hB : B.eval = C.eval.conjTranspose)
    (E : Finset (Bits n)) (j : Fin n) (p : Fin 1 ↪ Fin n) (base : Bits n)
    {r : ℝ} (hr : 0 < r) (k : ℕ) (F : Gadget G n n) {c : ℂ} (hc : c ≠ 0)
    (hF : F.matrix = c • Matrix.diagonal (fun y =>
      ((if y ∈ E then (if y j then r ^ k else 1) else 0 : ℝ) : ℂ)))
    (hE : ∀ x : Bits 1, 0 < (circuitLaw C (fillPorts p base x)).mass E) :
    let A := fun x : Bits 1 =>
      (circuitLaw C (fillPorts p base x)).mass (E.filter (fun y => y j = false)) +
        (circuitLaw C (fillPorts p base x)).mass (E.filter (fun y => y j = true)) * r ^ k
    ∃ u ∈ positiveRatioGroup G, (u : ℝ) = A (fun _ => false) / A (fun _ => true) := by
  dsimp only
  let A := fun x : Bits 1 =>
      (circuitLaw C (fillPorts p base x)).mass (E.filter (fun y => y j = false)) +
        (circuitLaw C (fillPorts p base x)).mass (E.filter (fun y => y j = true)) * r ^ k
  have hpos (x : Bits 1) : 0 < A x := by
    apply DiscreteRatioRigidity.mixture_pos_of_pos (FiniteLaw.mass_nonneg _ _) (FiniteLaw.mass_nonneg _ _) _ hr k
    rw [event_bit_split]
    exact hE x
  let T := restrictUnary (sandwichGadget C B F) p base
  have he (x : Bits 1) : T.matrix x x = c * (A x : ℂ) := by
    dsimp only [T]
    rw [restrictUnary_matrix, sandwichGadget_matrix, hB, hF,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, event_filter_sandwich]
  apply ratio_of_actual_unary_diagonal hG T hc (hpos (fun _ => false)) (hpos (fun _ => true))
  intro x
  rw [he]
  have hx : x = fun _ => x 0 := by funext i; exact congrArg x (Subsingleton.elim i 0)
  cases hb : x 0 <;> simp only [hb] at hx <;> simp [hx]

/-- The success probability of an actual diagonal unary is its diagonal entry's
squared modulus, because the physical postselection event sums all open outputs. -/
theorem diagonal_unary_success {G : Library} (T : Gadget G 1 1)
    (d : Bits 1 → ℂ) (hT : T.matrix = Matrix.diagonal d) (x : Bits 1) :
    (circuitLaw T.circuit (fillPorts T.inputPorts T.initialBits x)).mass (outputEvent T) =
      Complex.normSq (d x) := by
  rw [outputEvent_mass, hT]
  simp [Matrix.diagonal_apply, apply_ite Complex.normSq]

/-- A shared projective scalar contributes the same positive norm-square factor
for both selected input columns; the actual success probabilities are derived. -/
theorem scaled_diagonal_unary_success {G : Library} (T : Gadget G 1 1)
    (c : ℂ) (d : Bits 1 → ℝ)
    (hT : T.matrix = c • Matrix.diagonal (fun x => (d x : ℂ))) (x : Bits 1) :
    (circuitLaw T.circuit (fillPorts T.inputPorts T.initialBits x)).mass (outputEvent T) =
      Complex.normSq c * d x ^ 2 := by
  have he : T.matrix = Matrix.diagonal (fun x => c * (d x : ℂ)) := by
    rw [hT]
    ext y x
    simp [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  rw [diagonal_unary_success T _ he]
  simp [Complex.normSq_apply, pow_two]
  ring

end AmplitudeNorm.FilteredCircuitProbabilities
