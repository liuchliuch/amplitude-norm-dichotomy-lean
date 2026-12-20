import AmplitudeNorm.FixedFieldCoordinates
import PlanarHom.EncodingSizeBounds
import PlanarHom.ListFoldMachines
import PlanarHom.ConstantMachines
import PlanarHom.NatListSumMachines
import PlanarHom.ConditionalMachines

/-! Canonical bit-length bounds for products from the fixed entry alphabet. -/
noncomputable section
namespace AmplitudeNorm
open PlanarHom Complexity IntegerCoordinateBounds EncodingSizeBounds MachineComposition

/-- A polynomial fixed once per library, measured in the number of factors. -/
def Library.entryWordLengthPolynomial (G : Library) : Polynomial ℕ :=
  (coordinateOutputPolynomial G.fieldDimension (growthConstant G.clearedEntries)
    G.clearedEntries.denominator).comp (Polynomial.X + Polynomial.C 1)

theorem Library.entry_word_encoding_length_le (G : Library) (w : List G.EntryIndex) :
    (G.fieldEncoding.encode ((w.map G.fieldEntry).prod)).length ≤
      G.entryWordLengthPolynomial.eval w.length := by
  have h := rational_coordinates_length_le
    (C := growthConstant G.clearedEntries) (D := G.clearedEntries.denominator)
    (n := w.length + 1) (G.fieldCoordinates ((w.map G.fieldEntry).prod)) (by
      intro i
      refine ⟨numeratorWord G.clearedEntries w i,
        G.clearedEntries.denominator ^ (w.length + 1), ?_,
        G.entry_word_numerator_bound w i, le_rfl⟩
      rw [G.coordinates_entry_word, Rat.mkRat_eq_div, Nat.cast_pow])
  simpa [Library.entryWordLengthPolynomial, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Library.fieldEncoding, numberFieldEncoding, BitEncoding.retract,
    Library.fieldCoordinates] using h

/-- The actual multiplication machine bounds the encoded product with an
arbitrary initial field value. The bound is polynomial in its bits plus word length. -/
def Library.initialEntryWordLengthPolynomial (G : Library) : Polynomial ℕ :=
  (outputLengthPolynomial (Classical.choice G.fp_field_multiplication)).comp
    (Polynomial.C 2 * Polynomial.X + G.entryWordLengthPolynomial + Polynomial.C 1)

theorem Library.initial_entry_word_encoding_length_le (G : Library)
    (z : G.fixedField) (w : List G.EntryIndex) :
    (G.fieldEncoding.encode (z * (w.map G.fieldEntry).prod)).length ≤
      G.initialEntryWordLengthPolynomial.eval
        ((G.fieldEncoding.encode z).length + w.length) := by
  have ho := encoded_output_length_le (Classical.choice G.fp_field_multiplication)
    (z, (w.map G.fieldEntry).prod)
  have hw := G.entry_word_encoding_length_le w
  have hm := natPolynomial_monotone G.entryWordLengthPolynomial
    (Nat.le_add_left w.length (G.fieldEncoding.encode z).length)
  dsimp only at hm

  apply ho.trans
  rw [Library.initialEntryWordLengthPolynomial, Polynomial.eval_comp]
  apply natPolynomial_monotone
  simp only [BitEncoding.prod_length, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Exact accumulator semantics for the entry-word fold. -/
theorem Library.entry_word_foldl (G : Library) (z : G.fixedField)
    (w : List G.EntryIndex) :
    w.foldl (fun v a => v * G.fieldEntry a) z = z * (w.map G.fieldEntry).prod := by
  induction w generalizing z with
  | nil => simp
  | cons a w ih => simp only [List.foldl_cons, ih, List.map_cons, List.prod_cons, mul_assoc]

/-- Every prefix accumulator satisfies the same polynomial in the original input bits. -/
theorem Library.entry_word_prefix_encoding_length_le (G : Library)
    (e : BitEncoding G.EntryIndex) (z : G.fixedField) (w : List G.EntryIndex)
    (i : ℕ) :
    (G.fieldEncoding.encode ((w.take i).foldl (fun v a => v * G.fieldEntry a) z)).length ≤
      G.initialEntryWordLengthPolynomial.eval
        ((G.fieldEncoding.prod e.list).encode (z, w)).length := by
  rw [G.entry_word_foldl]
  apply (G.initial_entry_word_encoding_length_le z (w.take i)).trans
  apply natPolynomial_monotone
  have hw := BitEncoding.list_length_le e w
  have ht : (w.take i).length ≤ w.length := by simp only [List.length_take]; exact Nat.min_le_right _ _
  rw [BitEncoding.prod_length]
  dsimp only

  omega

/-- A compiled entry lookup yields a genuine bounded-fold multiplication machine.
The prefix-size invariant is discharged from the fixed alphabet's coordinate bounds. -/
theorem Library.fp_initial_entry_word (G : Library) (e : BitEncoding G.EntryIndex)
    (lookup : FP e G.fieldEncoding G.fieldEntry) :
    FP (G.fieldEncoding.prod e.list) G.fieldEncoding
      (fun p : G.fixedField × List G.EntryIndex => p.1 * (p.2.map G.fieldEntry).prod) := by
  have body : FP (G.fieldEncoding.prod e) G.fieldEncoding
      (fun p : G.fixedField × G.EntryIndex => p.1 * G.fieldEntry p.2) :=
    ((fp_id G.fieldEncoding).prodMap lookup).comp G.fp_field_multiplication
  have fold := ListFoldMachines.fp_foldl e G.fieldEncoding
    (fun v a => v * G.fieldEntry a) body G.initialEntryWordLengthPolynomial
    (fun z w i _ => G.entry_word_prefix_encoding_length_le e z w i)
  exact fold.congr (fun p => G.entry_word_foldl p.1 p.2)

/-- Word evaluation from the unit accumulator, using literal list input. -/
theorem Library.fp_entry_word (G : Library) (e : BitEncoding G.EntryIndex)
    (lookup : FP e G.fieldEncoding G.fieldEntry) :
    FP e.list G.fieldEncoding (fun w => (w.map G.fieldEntry).prod) := by
  have init := (fp_const e.list G.fieldEncoding (1 : G.fixedField)).pair
    (fp_id e.list)
  exact (init.comp (G.fp_initial_entry_word e lookup)).congr (fun w => by simp)

/-- Binary ranks in the finite library alphabet, including the empty alphabet. -/
def Library.entryEncoding (G : Library) : BitEncoding G.EntryIndex where
  encode a := BitEncoding.nat.encode (Fintype.equivFin G.EntryIndex a).val
  decode bits := BitEncoding.nat.decode bits |>.bind (fun n =>
    if h : n < Fintype.card G.EntryIndex then
      some ((Fintype.equivFin G.EntryIndex).symm ⟨n, h⟩) else none)
  decode_encode a := by
    rw [BitEncoding.decode_encode]
    simp only [Option.bind_some, dite_eq_left (Fintype.equivFin G.EntryIndex a).isLt]
    exact congrArg some ((Fintype.equivFin G.EntryIndex).symm_apply_apply a)

private theorem fp_entry_test (G : Library) (a : G.EntryIndex) :
    FP G.entryEncoding BitEncoding.bool (fun b => decide (b = a)) := by
  classical
  have hv := fp_code_view G.entryEncoding BitEncoding.nat
    (fun b => (Fintype.equivFin G.EntryIndex b).val) (fun _ => rfl)
  have ht := (hv.pair (fp_const G.entryEncoding BitEncoding.nat
    (Fintype.equivFin G.EntryIndex a).val)).comp NatListSumMachines.fp_equal
  exact ht.congr (fun b => by
    simp only [Function.comp_apply]
    congr 1
    apply propext
    exact Fin.val_injective.eq_iff.trans (Fintype.equivFin G.EntryIndex).injective.eq_iff)

/-- A finite decision tree of genuine comparisons and constant-output machines. -/
theorem Library.fp_entry_lookup (G : Library) :
    FP G.entryEncoding G.fieldEncoding G.fieldEntry := by
  classical
  have h (s : Finset G.EntryIndex) : FP G.entryEncoding G.fieldEncoding
      (fun a => if a ∈ s then G.fieldEntry a else 1) := by
    induction s using Finset.induction_on with
    | empty => simpa using fp_const G.entryEncoding G.fieldEncoding (1 : G.fixedField)
    | @insert a s ha ih =>
      exact ((fp_entry_test G a).ite (fp_const _ _ (G.fieldEntry a)) ih).congr
        (fun b => by by_cases hb : b = a <;> simp [hb])
  simpa using h Finset.univ

/-- Unconditional bit-machine evaluation of a varying entry word. -/
theorem Library.fp_entry_word_canonical (G : Library) :
    FP G.entryEncoding.list G.fieldEncoding (fun w => (w.map G.fieldEntry).prod) :=
  G.fp_entry_word G.entryEncoding G.fp_entry_lookup

end AmplitudeNorm
