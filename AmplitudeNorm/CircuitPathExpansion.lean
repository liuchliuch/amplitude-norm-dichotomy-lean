import AmplitudeNorm.FixedFieldCoordinates

/-! Explicit path expansion of literal circuits. Enumeration is exponential;
these are exact semantic and height bounds, not an efficient simulation claim. -/
noncomputable section
open scoped BigOperators
namespace AmplitudeNorm

/-- Entry words for all consistent paths, in execution order. -/
def Circuit.pathWords {G : Library} {n : ℕ} :
    Circuit G n → Bits n → Bits n → List (List G.EntryIndex)
  | [], x, y => if y = x then [[]] else []
  | p :: C, x, y => (Finset.univ.toList : List (Bits n)).flatMap fun z =>
      if ∀ i, i ∉ Set.range p.wires → z i = x i then
        (Circuit.pathWords C z y).map fun w =>
          ⟨p.gate, z ∘ p.wires, x ∘ p.wires⟩ :: w
      else []

theorem Circuit.pathWords_length {G : Library} {n : ℕ} (C : Circuit G n)
    (x y : Bits n) (w : List G.EntryIndex) (hw : w ∈ C.pathWords x y) :
    w.length = C.length := by
  classical
  induction C generalizing x y w with
  | nil =>
      simp only [pathWords] at hw
      split_ifs at hw <;> simp_all
  | cons p C ih =>
      simp only [pathWords, List.mem_flatMap] at hw
      obtain ⟨z, _, hz⟩ := hw
      split_ifs at hz with h
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
        simp [ih z y v hv]
      · simp at hz

/-- No more than one choice of a basis state per gate. -/
theorem Circuit.pathWords_count {G : Library} {n : ℕ} (C : Circuit G n)
    (x y : Bits n) :
    (C.pathWords x y).length ≤ (Fintype.card (Bits n)) ^ C.length := by
  classical
  induction C generalizing x y with
  | nil => simp only [pathWords]; split_ifs <;> simp
  | cons p C ih =>
      simp only [pathWords, List.length_flatMap, List.length_cons, pow_succ]
      calc
        _ ≤ ((Finset.univ.toList : List (Bits n)).map
            (fun _ => Fintype.card (Bits n) ^ C.length)).sum := by
          apply List.sum_le_sum
          intro k hk
          split_ifs <;> simp_all [List.length_map]
        _ = _ := by simp [Nat.mul_comm]

theorem Circuit.pathWords_count_qubits {G : Library} {n : ℕ} (C : Circuit G n)
    (x y : Bits n) : (C.pathWords x y).length ≤ (2 ^ n) ^ C.length := by
  simpa [Bits] using C.pathWords_count x y

/-- Exact complex amplitude, with zero entries allowed in the path words. -/
theorem Circuit.pathWords_eval {G : Library} {n : ℕ} (C : Circuit G n)
    (x y : Bits n) :
    C.eval y x = ((C.pathWords x y).map fun w =>
      (w.map (fun i => G.matrix i.1 i.2.1 i.2.2)).prod).sum := by
  classical
  induction C generalizing x y with
  | nil => simp only [pathWords]; split_ifs <;> simp_all
  | cons p C ih =>
      simp only [Circuit.eval_cons, Matrix.mul_apply, pathWords]
      rw [List.map_flatMap, List.flatMap_def, List.sum_flatten]
      simp only [List.map_map, Function.comp_def]
      rw [Finset.sum_map_toList]
      apply Finset.sum_congr rfl
      intro z _
      split_ifs with h
      · simp only [List.map_map, Function.comp_def, List.map_cons, List.prod_cons]
        rw [List.sum_map_mul_left]
        rw [← ih]
        simp only [PlacedGate.matrix, if_pos h, mul_comm]
        rfl
      · simp only [PlacedGate.matrix, if_neg h, mul_zero, List.map_nil, List.sum_nil]

/-- Finite indexing retains repeated paths, rather than deduplicating equal words. -/
def Circuit.pathWord {G : Library} {n : ℕ} (C : Circuit G n) (x y : Bits n)
    (j : Fin (C.pathWords x y).length) : List G.EntryIndex :=
  (C.pathWords x y).get j

theorem Circuit.pathWord_length {G : Library} {n : ℕ} (C : Circuit G n)
    (x y : Bits n) (j : Fin (C.pathWords x y).length) :
    (C.pathWord x y j).length = C.length :=
  C.pathWords_length x y _ (List.get_mem _ _)

private theorem sum_list_get {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) :
    ∑ j : Fin l.length, f (l.get j) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ l.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

/-- The sum is the lifted literal circuit amplitude, not merely an abstract family. -/
theorem Circuit.pathWord_fieldEval {G : Library} {n : ℕ} (C : Circuit G n)
    (x y : Bits n) :
    C.fieldEval y x = ∑ j, ((C.pathWord x y j).map G.fieldEntry).prod := by
  apply Subtype.ext
  simp only [Circuit.fieldEval_coe, IntermediateField.coe_sum]
  change C.eval y x = ∑ j, ((((C.pathWord x y j).map G.fieldEntry).prod : G.fixedField) : ℂ)
  simp_rw [G.entry_word_coe]
  rw [show (∑ j, ((C.pathWord x y j).map (fun i => G.matrix i.1 i.2.1 i.2.2)).prod) =
      ((C.pathWords x y).map (fun w => (w.map (fun i => G.matrix i.1 i.2.1 i.2.2)).prod)).sum from
    (by simpa only [Circuit.pathWord] using
      sum_list_get (C.pathWords x y) (fun w => (w.map (fun i => G.matrix i.1 i.2.1 i.2.2)).prod))]
  exact C.pathWords_eval x y

open PlanarHom.IntegerCoordinateBounds

/-- Explicit integer numerator for an actual circuit amplitude. -/
def Circuit.pathNumerator {G : Library} {n : ℕ} (C : Circuit G n)
    (x y : Bits n) (i : Fin G.fieldDimension) : ℤ :=
  ∑ j, numeratorWord G.clearedEntries (C.pathWord x y j) i

/-- Exact circuit coordinates with denominator depending only on gate count. -/
theorem Circuit.coordinates_pathNumerator {G : Library} {n : ℕ} (C : Circuit G n)
    (x y : Bits n) (i : Fin G.fieldDimension) :
    G.fieldCoordinates (C.fieldEval y x) i =
      (C.pathNumerator x y i : ℚ) /
        (G.clearedEntries.denominator : ℚ) ^ (C.length + 1) := by
  rw [C.pathWord_fieldEval x y]
  exact G.coordinates_sum_entry_words (C.pathWord x y) C.length (C.pathWord_length x y) i

/-- Exponential coordinate height of the literal amplitude. Logarithms of this
bound grow at most proportionally to width times length and length. -/
theorem Circuit.pathNumerator_bound {G : Library} {n : ℕ} (C : Circuit G n)
    (x y : Bits n) (i : Fin G.fieldDimension) :
    (C.pathNumerator x y i).natAbs ≤
      (2 ^ n) ^ C.length * growthConstant G.clearedEntries ^ (C.length + 1) := by
  have h := G.sum_entry_words_numerator_bound (C.pathWord x y) C.length
    (C.pathWord_length x y) i
  simp only [Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (by simpa [Bits] using C.pathWords_count x y))

end AmplitudeNorm
