import AmplitudeNorm.LiveWireNetwork
import AmplitudeNorm.FilteredCircuitProbabilities

/-! Physical diagonal filters and computational projectors, with every postselection
implemented by gadget composition and deferred to the final boundary. -/
namespace AmplitudeNorm.PhysicalDiagonalFilters
open CircuitTensor LiveWireNetwork

/-- One actual unary gadget placed on one chosen wire, bypassing the others. -/
noncomputable def placeUnary {G : Library} {n : ℕ} (T : Gadget G 1 1)
    (p : Fin 1 ↪ Fin (1+n)) : Gadget G (1+n) (1+n) := (Step.placed T p p).compile

theorem placed_coordinates_eq_iff {n : ℕ} (p : Fin 1 ↪ Fin (1+n)) (x y : Bits (1+n)) :
    y = x ↔ y ∘ p = x ∘ p ∧
      y ∘ placementPermutation p ∘ right 1 n = x ∘ placementPermutation p ∘ right 1 n := by
  constructor
  · intro h; subst y; exact ⟨rfl, rfl⟩
  · rintro ⟨hp, hb⟩
    funext i
    obtain ⟨j, rfl⟩ := (placementPermutation p).surjective i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · change y (placementPermutation p (left 1 n j)) = x (placementPermutation p (left 1 n j))
      simpa only [placementPermutation_on, Function.comp_apply] using congrFun hp j
    · exact congrFun hb j

/-- Placement of a diagonal physical unary is a diagonal physical full-width map. -/
theorem placeUnary_diagonal {G : Library} {n : ℕ} (T : Gadget G 1 1)
    (p : Fin 1 ↪ Fin (1+n)) (d : Bits 1 → ℂ) (hT : T.matrix = Matrix.diagonal d) :
    (placeUnary T p).matrix = Matrix.diagonal (fun x => d (x ∘ p)) := by
  classical
  ext y x
  rw [placeUnary, Step.compile_matrix, Step.placed_matrix, hT]
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hp : y ∘ p = x ∘ p <;>
    by_cases hb : y ∘ placementPermutation p ∘ right 1 n = x ∘ placementPermutation p ∘ right 1 n
  all_goals have he := placed_coordinates_eq_iff p x y
  all_goals simp_all

/-- Computational projection is an actual effect followed by an actual preparation. -/
noncomputable def bitProjector (G : Library) (b : Bool) : Gadget G 1 1 :=
  GadgetComposition.compose (postselect G (fun _ => b)) (prepare G (fun _ => b))

theorem bitProjector_matrix (G : Library) (b : Bool) :
    (bitProjector G b).matrix = Matrix.diagonal (fun x : Bits 1 => if x 0 = b then 1 else 0) := by
  classical
  ext y x
  rw [bitProjector, GadgetComposition.compose_matrix, Matrix.mul_apply]
  simp only [prepare_matrix, postselect_matrix, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Nat.pow_zero, one_smul, Matrix.diagonal_apply]
  have hx : x = (fun _ => b) ↔ x 0 = b := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; simpa only [Subsingleton.elim i 0] using h
  have hy : y = (fun _ => b) ↔ y 0 = b := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; simpa only [Subsingleton.elim i 0] using h
  by_cases hyx : y = x
  · subst y; simp [hx, eq_comm]
  · by_cases hxb : x 0 = b <;> by_cases hyb : y 0 = b <;> simp_all [eq_comm]

/-- A chosen wire as an ordered unary port. -/
def wirePort {n : ℕ} (j : Fin (1+n)) : Fin 1 ↪ Fin (1+n) :=
  ⟨fun _ => j, fun _ _ _ => Subsingleton.elim _ _⟩

@[simp] theorem wirePort_apply {n : ℕ} (j : Fin (1+n)) (i : Fin 1) : wirePort j i = j := rfl

/-- A literal partial computational assignment, including repeated compatible pins. -/
noncomputable def pinEvent {n : ℕ} : List (Fin (1+n) × Bool) → Finset (Bits (1+n))
  | [] => Finset.univ
  | (j,b) :: ps => (pinEvent ps).filter (fun x => x j = b)

/-- Physical implementation of all the pins; intermediate effects are deferred by compose. -/
noncomputable def pinProjection (G : Library) {n : ℕ} :
    List (Fin (1+n) × Bool) → Gadget G (1+n) (1+n)
  | [] => GadgetNetwork.identity G (1+n)
  | (j,b) :: ps => GadgetComposition.compose
      (placeUnary (bitProjector G b) (wirePort j)) (pinProjection G ps)

theorem pinProjection_matrix (G : Library) {n : ℕ} (ps : List (Fin (1+n) × Bool)) :
    (pinProjection G ps).matrix = Matrix.diagonal (fun x => if x ∈ pinEvent ps then (1 : ℂ) else 0) := by
  classical
  induction ps with
  | nil => simp [pinProjection, pinEvent, GadgetNetwork.identity_matrix, Matrix.diagonal_one]
  | cons jb ps ih =>
    obtain ⟨j,b⟩ := jb
    rw [pinProjection, GadgetComposition.compose_matrix, ih,
      placeUnary_diagonal _ _ _ (bitProjector_matrix G b), Matrix.diagonal_mul_diagonal]
    ext x y
    simp only [pinEvent, Finset.mem_filter, Matrix.diagonal_apply, Function.comp_apply, wirePort_apply]
    split_ifs <;> simp_all

/-- Physical serial repetition of an actual unary, including its scalar. -/
noncomputable def repeatUnary {G : Library} (T : Gadget G 1 1) : ℕ → Gadget G 1 1
  | 0 => GadgetNetwork.identity G 1
  | k+1 => GadgetComposition.compose (repeatUnary T k) T

theorem repeatUnary_matrix {G : Library} (T : Gadget G 1 1) (k : ℕ) :
    (repeatUnary T k).matrix = T.matrix ^ k := by
  induction k with
  | zero => simp [repeatUnary, GadgetNetwork.identity_matrix]
  | succ k ih => simp [repeatUnary, GadgetComposition.compose_matrix, ih, pow_succ']

theorem repeatUnary_filter {G : Library} (T : Gadget G 1 1) (c : ℂ) (r : ℝ)
    (hT : T.matrix = c • Matrix.diagonal (fun x : Bits 1 => ((if x 0 then r else 1 : ℝ) : ℂ))) (k : ℕ) :
    (repeatUnary T k).matrix = Matrix.diagonal
      (fun x : Bits 1 => c ^ k * ((if x 0 then r ^ k else 1 : ℝ) : ℂ)) := by
  rw [repeatUnary_matrix, hT, ← Matrix.diagonal_smul, Matrix.diagonal_pow]
  congr 1
  ext x
  cases hx : x 0 <;> simp [hx, smul_eq_mul, mul_pow]

/-- The full-width actual event/filter gadget. No normalized filter is added as a gate. -/
noncomputable def eventFilter {G : Library} {n : ℕ} (T : Gadget G 1 1)
    (ps : List (Fin (1+n) × Bool)) (j : Fin (1+n)) (k : ℕ) : Gadget G (1+n) (1+n) :=
  GadgetComposition.compose (pinProjection G ps) (placeUnary (repeatUnary T k) (wirePort j))

theorem eventFilter_matrix {G : Library} {n : ℕ} (T : Gadget G 1 1) (c : ℂ) (r : ℝ)
    (hT : T.matrix = c • Matrix.diagonal (fun x : Bits 1 => ((if x 0 then r else 1 : ℝ) : ℂ)))
    (ps : List (Fin (1+n) × Bool)) (j : Fin (1+n)) (k : ℕ) :
    (eventFilter T ps j k).matrix = c ^ k • Matrix.diagonal (fun x =>
      ((if x ∈ pinEvent ps then (if x j then r ^ k else 1) else 0 : ℝ) : ℂ)) := by
  classical
  rw [eventFilter, GadgetComposition.compose_matrix, pinProjection_matrix,
    placeUnary_diagonal _ _ _ (repeatUnary_filter T c r hT k), Matrix.diagonal_mul_diagonal]
  ext y x
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, Function.comp_apply, wirePort_apply]
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all

/-- All filtered-gadget ratio premises are now supplied by physical construction:
serial copies of T, computational pins, the circuit, and its explicit backward circuit. -/
theorem physical_filtered_ratio_mem {G : Library} (hG : ¬ G.HasForwardCoherence)
    {n : ℕ} (T : Gadget G 1 1) {c : ℂ} (hc : c ≠ 0) {r : ℝ} (hr : 0 < r)
    (hT : T.matrix = c • Matrix.diagonal (fun x : Bits 1 => ((if x 0 then r else 1 : ℝ) : ℂ)))
    (C B : Circuit G (1+n)) (hB : B.eval = C.eval.conjTranspose)
    (ps : List (Fin (1+n) × Bool)) (j : Fin (1+n))
    (p : Fin 1 ↪ Fin (1+n)) (base : Bits (1+n)) (k : ℕ)
    (hE : ∀ x : Bits 1,
      0 < (FilteredCircuitProbabilities.circuitLaw C (fillPorts p base x)).mass (pinEvent ps)) :
    let A := fun x : Bits 1 =>
      (FilteredCircuitProbabilities.circuitLaw C (fillPorts p base x)).mass
        ((pinEvent ps).filter (fun y => y j = false)) +
      (FilteredCircuitProbabilities.circuitLaw C (fillPorts p base x)).mass
        ((pinEvent ps).filter (fun y => y j = true)) * r ^ k
    ∃ u ∈ FilteredCircuitProbabilities.positiveRatioGroup G,
      (u : ℝ) = A (fun _ => false) / A (fun _ => true) :=
  FilteredCircuitProbabilities.filtered_sandwich_ratio_mem hG C B hB
    (pinEvent ps) j p base hr k (eventFilter T ps j k) (pow_ne_zero k hc)
    (eventFilter_matrix T c r hT ps j k) hE

end AmplitudeNorm.PhysicalDiagonalFilters
