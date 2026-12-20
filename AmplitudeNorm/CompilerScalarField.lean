import AmplitudeNorm.MatrixWordEntryMachineRaw
import AmplitudeNorm.DataFieldRelativeModulus

/-! Actual shared number field and genuine FP evaluation for a fixed algebraic
matrix alphabet and finite target/frame scalar constants. -/
noncomputable section
namespace AmplitudeNorm.CompilerScalarField
open PlanarHom Complexity

 theorem exists_evaluator {n t u : ℕ}
    (C : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) ℂ)
    (hC : ∀ i j k, IsAlgebraic ℚ (C i j k))
    (c : Fin u → ℂ) (hc : ∀ r, IsAlgebraic ℚ (c r)) :
    ∃ F : AlgebraicDataField, ∃ eval : Fin u → List ℕ → F.fixedField,
      (∀ r, FP BitEncoding.nat.list F.fieldEncoding (eval r)) ∧
      (∀ r (w : List (Fin t)), (eval r (w.map Fin.val) : ℂ) =
        c r * ProjectiveWords.matrixWord C w none none) := by
  let constants : (Fin t × Option (Fin n) × Option (Fin n)) ⊕ Fin u → ℂ :=
    Sum.elim (fun ijk => C ijk.1 ijk.2.1 ijk.2.2) c
  have ha : ∀ a, IsAlgebraic ℚ (constants a) := by
    intro a
    cases a with
    | inl a => exact hC _ _ _
    | inr r => exact hc r
  let F := AlgebraicDataField.ofFamily constants ha
  let CF : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField :=
    fun i j k => ⟨C i j k, AlgebraicDataField.family_mem constants ha (.inl (i,j,k))⟩
  let cF : Fin u → F.fixedField :=
    fun r => ⟨c r, AlgebraicDataField.family_mem constants ha (.inr r)⟩
  let eval : Fin u → List ℕ → F.fixedField :=
    fun r tags => cF r * MatrixWordEntryMachine.rawEntry F CF tags
  refine ⟨F, eval, ?_, ?_⟩
  · intro r
    exact ((fp_const _ F.fieldEncoding (cF r)).pair
      (MatrixWordEntryMachine.fp_rawEntry F CF)).comp F.fp_field_multiplication
  · intro r w
    change ((cF r * MatrixWordEntryMachine.rawEntry F CF (w.map Fin.val) : F.fixedField) : ℂ) = _
    rw [MatrixWordEntryMachine.rawEntry_map_val]
    have hw : (ProjectiveWords.matrixWord CF w).map F.fixedField.subtype =
        ProjectiveWords.matrixWord C w := by
      induction w with
      | nil => simp [ProjectiveWords.matrixWord]
      | cons i w ih =>
        simp only [ProjectiveWords.matrixWord, Matrix.map_mul, ih]
        rfl
    change c r * ((ProjectiveWords.matrixWord CF w).map F.fixedField.subtype) none none = _
    rw [hw]

/-- Relative modulus evaluation for the actual fixed-matrix-word scalar is
polynomial in the serialized word and unary requested precision. -/
theorem exists_modulus_evaluator {n t u : ℕ}
    (C : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) ℂ)
    (hC : ∀ i j k, IsAlgebraic ℚ (C i j k))
    (c : Fin u → ℂ) (hc : ∀ r, IsAlgebraic ℚ (c r)) :
    ∃ approx : Fin u → List ℕ × ℕ → ℚ,
      (∀ r, FP (BitEncoding.nat.list.prod BitEncoding.unaryNat) BitEncoding.rat (approx r)) ∧
      (∀ r (w : List (Fin t)) p,
        |(approx r (w.map Fin.val, p) : ℝ) -
          ‖c r * ProjectiveWords.matrixWord C w none none‖| ≤
          ‖c r * ProjectiveWords.matrixWord C w none none‖ / (2 : ℝ)^p) := by
  obtain ⟨F, eval, hfp, he⟩ := exists_evaluator C hC c hc
  let approx : Fin u → List ℕ × ℕ → ℚ :=
    fun r wp => F.relativeModulusAlgorithm.approximate (eval r wp.1) wp.2
  refine ⟨approx, ?_, ?_⟩
  · intro r
    exact (((PairProjectionMachines.fp_fst BitEncoding.nat.list BitEncoding.unaryNat).comp (hfp r)).pair
      (PairProjectionMachines.fp_snd BitEncoding.nat.list BitEncoding.unaryNat)).comp F.relativeModulus_fp
  · intro r w p
    simpa only [approx, he] using F.relativeModulus_relative_error (eval r (w.map Fin.val)) p

end AmplitudeNorm.CompilerScalarField
