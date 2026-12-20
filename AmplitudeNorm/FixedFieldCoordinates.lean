import AmplitudeNorm.FixedField
import PlanarHom.FixedFieldArithmeticMachines

/-! Exact coordinates and genuine bit-machine arithmetic in the library's number
field. The basis is fixed once per library, not computed uniformly from algebraic
input specifications. No variable-width circuit simulation complexity or relative
modulus approximation theorem is asserted here. -/
noncomputable section
open scoped BigOperators
open Matrix
namespace AmplitudeNorm
open PlanarHom.IntegerCoordinateBounds

abbrev Library.fieldDimension (G : Library) := Module.finrank ℚ G.fixedField

/-- A finite rational basis fixed with the gate library. -/
def Library.fieldBasis (G : Library) :
    Module.Basis (Fin G.fieldDimension) ℚ G.fixedField :=
  Module.finBasis ℚ G.fixedField

def Library.fieldCoordinates (G : Library) :
    G.fixedField ≃ₗ[ℚ] (Fin G.fieldDimension → ℚ) := G.fieldBasis.equivFun

/-- Literal library entries, now in the common field. -/
def Library.fieldEntry (G : Library) (i : G.EntryIndex) : G.fixedField :=
  ⟨G.matrix i.1 i.2.1 i.2.2, G.matrix_mem_fixedField _ _ _⟩

def PlacedGate.fieldMatrix {G : Library} {n : ℕ} (p : PlacedGate G n) :
    Matrix (Bits n) (Bits n) G.fixedField :=
  fun x y => ⟨p.matrix x y, p.matrix_mem_fixedField x y⟩

def Circuit.fieldEval {G : Library} {n : ℕ} (C : Circuit G n) :
    Matrix (Bits n) (Bits n) G.fixedField :=
  fun x y => ⟨C.eval x y, C.eval_mem_fixedField x y⟩

@[simp] theorem Circuit.fieldEval_coe {G : Library} {n : ℕ}
    (C : Circuit G n) (x y : Bits n) : (C.fieldEval x y : ℂ) = C.eval x y := rfl

@[simp] theorem Circuit.fieldEval_nil {G : Library} {n : ℕ} :
    Circuit.fieldEval ([] : Circuit G n) = 1 := by
  classical
  ext x y
  simp only [Circuit.fieldEval, Circuit.eval_nil, Matrix.one_apply]
  split_ifs <;> rfl

@[simp] theorem Circuit.fieldEval_cons {G : Library} {n : ℕ}
    (p : PlacedGate G n) (C : Circuit G n) :
    Circuit.fieldEval (p :: C) = C.fieldEval * p.fieldMatrix := by
  ext x y
  simp [Circuit.fieldEval, PlacedGate.fieldMatrix, Matrix.mul_apply]

/-- Coordinates multiply by the actual rational multiplication matrix. -/
theorem Library.coordinates_mul (G : Library) (x y : G.fixedField) :
    G.fieldCoordinates (x * y) =
      multiplicationMatrix G.fieldBasis y *ᵥ G.fieldCoordinates x :=
  (multiplicationMatrix_mulVec G.fieldBasis y x).symm

/-- Matrix product semantics in the fixed basis, including the internal index sum. -/
theorem Library.coordinates_matrix_mul (G : Library) {α β γ : Type*} [Fintype β]
    (A : Matrix α β G.fixedField) (B : Matrix β γ G.fixedField)
    (a : α) (c : γ) (i : Fin G.fieldDimension) :
    G.fieldCoordinates ((A * B) a c) i =
      ∑ b, ∑ j, multiplicationMatrix G.fieldBasis (B b c) i j *
        G.fieldCoordinates (A a b) j := by
  simp only [Matrix.mul_apply, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [G.coordinates_mul]
  rfl

/-- This is a recurrence for the literal circuit, not an abstract cost oracle. -/
theorem Circuit.coordinates_cons {G : Library} {n : ℕ}
    (p : PlacedGate G n) (C : Circuit G n) (x y : Bits n)
    (i : Fin G.fieldDimension) :
    G.fieldCoordinates (Circuit.fieldEval (p :: C) x y) i =
      ∑ z, ∑ j, multiplicationMatrix G.fieldBasis (p.fieldMatrix z y) i j *
        G.fieldCoordinates (C.fieldEval x z) j := by
  rw [Circuit.fieldEval_cons]
  exact G.coordinates_matrix_mul _ _ _ _ _

/-- One positive denominator clears the entire finite library alphabet. -/
def Library.clearedEntries (G : Library) :
    ClearedCoordinates G.fieldBasis G.fieldEntry :=
  Classical.choice (exists_clearedCoordinates G.fieldBasis G.fieldEntry)

/-- Exact rational coordinates of arbitrary words in actual gate entries. -/
theorem Library.coordinates_entry_word (G : Library) (w : List G.EntryIndex)
    (i : Fin G.fieldDimension) :
    G.fieldCoordinates ((w.map G.fieldEntry).prod) i =
      (numeratorWord G.clearedEntries w i : ℚ) /
        (G.clearedEntries.denominator : ℚ) ^ (w.length + 1) :=
  coordinates_word G.fieldBasis G.clearedEntries w i

/-- Coordinate numerator growth is exponential in length, with a fixed base. -/
theorem Library.entry_word_numerator_bound (G : Library) (w : List G.EntryIndex)
    (i : Fin G.fieldDimension) :
    (numeratorWord G.clearedEntries w i).natAbs ≤
      growthConstant G.clearedEntries ^ (w.length + 1) :=
  numeratorWord_bound G.fieldBasis G.clearedEntries w i

/-- The word evaluated in the number field is the original complex product. -/
theorem Library.entry_word_coe (G : Library) (w : List G.EntryIndex) :
    (((w.map G.fieldEntry).prod : G.fixedField) : ℂ) =
      (w.map (fun i => G.matrix i.1 i.2.1 i.2.2)).prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
      change G.matrix a.1 a.2.1 a.2.2 * (((w.map G.fieldEntry).prod : G.fixedField) : ℂ) = _
      rw [ih]
      rfl

/-- Equal-length sums of actual entry words have one common denominator. -/
theorem Library.coordinates_sum_entry_words (G : Library) {J : Type*} [Fintype J]
    (words : J → List G.EntryIndex) (L : ℕ)
    (hlen : ∀ j, (words j).length = L) (i : Fin G.fieldDimension) :
    G.fieldCoordinates (∑ j, ((words j).map G.fieldEntry).prod) i =
      ((∑ j, numeratorWord G.clearedEntries (words j) i : ℤ) : ℚ) /
        (G.clearedEntries.denominator : ℚ) ^ (L + 1) :=
  coordinates_sum_words G.fieldBasis G.clearedEntries words L hlen i

/-- Summation costs only a factor equal to the number of summands in this bound. -/
theorem Library.sum_entry_words_numerator_bound (G : Library) {J : Type*} [Fintype J]
    (words : J → List G.EntryIndex) (L : ℕ)
    (hlen : ∀ j, (words j).length = L) (i : Fin G.fieldDimension) :
    (∑ j, numeratorWord G.clearedEntries (words j) i).natAbs ≤
      Fintype.card J * growthConstant G.clearedEntries ^ (L + 1) :=
  sum_words_numerator_bound G.fieldBasis G.clearedEntries words L hlen i

/-- Every literal gadget entry has exact common-denominator integer coordinates. -/
theorem Gadget.entry_coordinate_certificate {G : Library} {m n : ℕ}
    (T : Gadget G m n) (y : Bits n) (x : Bits m) :
    Nonempty (PlanarHom.FieldCoordinateCertificates.Certificate G.fieldBasis
      (⟨T.matrix y x, T.matrix_mem_fixedField y x⟩ : G.fixedField)) :=
  PlanarHom.FieldCoordinateCertificates.exists_certificate G.fieldBasis _

open PlanarHom Complexity ArithmeticCircuitPrimitives

/-- Canonical framed binary rational coordinates, with fixed basis and dimension. -/
def Library.fieldEncoding (G : Library) : BitEncoding G.fixedField :=
  numberFieldEncoding G.fieldBasis

theorem Library.fp_field_addition (G : Library) :
    FP (G.fieldEncoding.prod G.fieldEncoding) G.fieldEncoding
      (fun p : G.fixedField × G.fixedField => p.1 + p.2) :=
  FixedFieldArithmetic.fp_addition G.fieldBasis

theorem Library.fp_field_multiplication (G : Library) :
    FP (G.fieldEncoding.prod G.fieldEncoding) G.fieldEncoding
      (fun p : G.fixedField × G.fixedField => p.1 * p.2) :=
  FixedFieldArithmetic.fp_multiplication G.fieldBasis

theorem Library.fp_field_inverse (G : Library) :
    FP G.fieldEncoding G.fieldEncoding (fun x : G.fixedField => x⁻¹) :=
  FixedFieldArithmetic.fp_inverse G.fieldBasis

theorem Library.fp_field_division (G : Library) :
    FP (G.fieldEncoding.prod G.fieldEncoding) G.fieldEncoding
      (fun p : G.fixedField × G.fixedField => p.1 / p.2) :=
  FixedFieldArithmetic.fp_division G.fieldBasis

theorem Library.fp_field_equality (G : Library) [DecidableEq G.fixedField] :
    FP (G.fieldEncoding.prod G.fieldEncoding) BitEncoding.bool
      (fun p : G.fixedField × G.fixedField => decide (p.1 = p.2)) :=
  FixedFieldArithmetic.fp_equality G.fieldBasis

end AmplitudeNorm
