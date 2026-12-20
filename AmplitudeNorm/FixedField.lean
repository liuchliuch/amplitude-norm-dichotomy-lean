import AmplitudeNorm.PhysicalModel
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# One number field for a finite gate library

All literal circuit and postselected gadget entries belong to the same finite
extension of ℚ inside ℂ. This is a statement about exact mathematical values;
it makes no assertion about encodings, bit lengths, or evaluation time.
-/
namespace AmplitudeNorm

/-- The finite dependent index type of all entries of a library. -/
abbrev Library.EntryIndex (G : Library) :=
  Σ g : Fin G.gateCount, Bits (G.arity g) × Bits (G.arity g)

/-- All entries, including entries of different gate arities. -/
def Library.entrySet (G : Library) : Set ℂ :=
  Set.range (fun i : G.EntryIndex => G.matrix i.1 i.2.1 i.2.2)

theorem Library.entrySet_finite (G : Library) : G.entrySet.Finite :=
  Set.finite_range _

/-- This field depends on the library only, not the circuit width or length. -/
noncomputable def Library.fixedField (G : Library) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ G.entrySet

theorem Library.matrix_mem_fixedField (G : Library) (g : Fin G.gateCount)
    (x y : Bits (G.arity g)) : G.matrix g x y ∈ G.fixedField :=
  IntermediateField.subset_adjoin ℚ G.entrySet ⟨⟨g, x, y⟩, rfl⟩

theorem PlacedGate.matrix_mem_fixedField {G : Library} {n : ℕ}
    (p : PlacedGate G n) (x y : Bits n) : p.matrix x y ∈ G.fixedField := by
  classical
  unfold PlacedGate.matrix
  split_ifs
  · exact G.matrix_mem_fixedField _ _ _
  · exact G.fixedField.zero_mem

theorem Circuit.eval_mem_fixedField {G : Library} {n : ℕ}
    (C : Circuit G n) (x y : Bits n) : C.eval x y ∈ G.fixedField := by
  classical
  induction C generalizing x y with
  | nil =>
      simp only [Circuit.eval_nil, Matrix.one_apply]
      split_ifs
      · exact G.fixedField.one_mem
      · exact G.fixedField.zero_mem
  | cons p ps ih =>
      simp only [Circuit.eval_cons, Matrix.mul_apply]
      exact G.fixedField.sum_mem fun z _ =>
        G.fixedField.mul_mem (ih x z) (p.matrix_mem_fixedField z y)

theorem Circuit.amplitude_mem_fixedField {G : Library} {n : ℕ}
    (C : Circuit G n) (x y : Bits n) : C.amplitude x y ∈ G.fixedField :=
  C.eval_mem_fixedField y x

theorem Gadget.matrix_mem_fixedField {G : Library} {m n : ℕ}
    (T : Gadget G m n) (y : Bits n) (x : Bits m) : T.matrix y x ∈ G.fixedField :=
  T.circuit.amplitude_mem_fixedField _ _

/-- The common field is a number field, because its finite generators are algebraic. -/
noncomputable instance Library.fixedField_finiteDimensional (G : Library) :
    FiniteDimensional ℚ G.fixedField := by
  let : Finite G.entrySet := G.entrySet_finite.to_subtype
  apply IntermediateField.finiteDimensional_adjoin
  rintro _ ⟨⟨g, x, y⟩, rfl⟩
  exact (G.algebraic g x y).isIntegral

theorem Library.isAlgebraic_of_mem_fixedField (G : Library) {z : ℂ}
    (hz : z ∈ G.fixedField) : IsAlgebraic ℚ z :=
  IntermediateField.isAlgebraic_iff.mp
    (IsAlgebraic.of_finite ℚ (⟨z, hz⟩ : G.fixedField))

theorem Circuit.eval_isAlgebraic {G : Library} {n : ℕ}
    (C : Circuit G n) (x y : Bits n) : IsAlgebraic ℚ (C.eval x y) :=
  G.isAlgebraic_of_mem_fixedField (C.eval_mem_fixedField x y)

theorem Gadget.matrix_isAlgebraic {G : Library} {m n : ℕ}
    (T : Gadget G m n) (y : Bits n) (x : Bits m) : IsAlgebraic ℚ (T.matrix y x) :=
  G.isAlgebraic_of_mem_fixedField (T.matrix_mem_fixedField y x)

end AmplitudeNorm
