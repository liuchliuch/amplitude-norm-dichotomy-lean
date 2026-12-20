import AmplitudeNorm.CoherentMeasurementRecoverySymbolic
import AmplitudeNorm.CoherentMeasurementRecoveryCoefficients

/-! Automatic extraction of homogeneous minor coefficient certificates from
nonzero final product-boundary contraction witnesses. -/
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery

variable {R : Type*} [CommRing R]

/-- The two literal unmeasured slices of a chosen row minor. -/
def rowSlice {n : ℕ} (A : Matrix (Bits (n+2)) (Bits 1) R)
    (rows : Bits 1 → Bits (n+1)) (b : Bool) : Matrix (Fin 2) (Fin 2) R :=
  fun i j => A (Fin.cons b (rows (CompactUnary.unaryFin i))) (CompactUnary.unaryFin j)

/-- A child row minor is exactly the determinant of a two-matrix pencil. -/
theorem pinRows_minor_eq_pencil {n : ℕ} (A : Matrix (Bits (n+2)) (Bits 1) R)
    (rows : Bits 1 → Bits (n+1)) (e : Bool → R) :
    ((pinRows A e).submatrix rows id).det =
      (e false • rowSlice A rows false + e true • rowSlice A rows true).det := by
  rw [← Matrix.det_submatrix_equiv_self CompactUnary.unaryFin]
  congr 1

/-- Produce a literal minor, its NONZERO homogeneous coefficient array, and
the reconstruction identity directly from the final nonzero witness.
This statement works over the full remaining-variable polynomial ring. -/
theorem extract_nonzero_minor_coefficients (n : ℕ)
    (A : Matrix (Bits (n+2)) (Bits 1) R) (E : Fin (n+1) → Bool → R)
    (P : R) (h : P * (productOutputContraction (n+1) A E).det ≠ 0) :
    ∃ rows : Bits 1 → Bits (n+1),
      minorCoefficients (rowSlice A rows false) (rowSlice A rows true) ≠ 0 ∧
      ∀ e : Bool → R, ((pinRows A e).submatrix rows id).det =
        minorCoefficients (rowSlice A rows false) (rowSlice A rows true) 0 * e false^2 +
        minorCoefficients (rowSlice A rows false) (rowSlice A rows true) 1 * e false*e true +
        minorCoefficients (rowSlice A rows false) (rowSlice A rows true) 2 * e true^2 := by
  obtain ⟨rows, hr⟩ := child_minor_ne_zero_of_total_witness n A E P h
  refine ⟨rows, ?_, ?_⟩
  · rw [pinRows_minor_eq_pencil] at hr
    exact minorCoefficients_ne_zero_of_det_pencil _ _ _ _ hr
  · intro e
    rw [pinRows_minor_eq_pencil, det_pencil_coefficients]

/-- Every later numerical evaluation of the remaining variables obeys the
same extracted degree-two binary coefficient identity. Extraction itself
never evaluates any remaining variable. -/
theorem eval_extracted_minor {n : ℕ} (A : Matrix (Bits (n+2)) (Bits 1) R)
    (rows : Bits 1 → Bits (n+1)) (φ : R →+* ℂ) (v : ℂ × ℂ) :
    ((pinRows (A.map φ) (fun b => if b then v.2 else v.1)).submatrix rows id).det =
      ProjectiveGrid.binaryEval 2
        (fun i => φ (minorCoefficients (rowSlice A rows false) (rowSlice A rows true) i)) v := by
  rw [pinRows_minor_eq_pencil]
  change (v.1 • (rowSlice A rows false).map φ +
    v.2 • (rowSlice A rows true).map φ).det = _
  exact eval_minor_coefficients φ _ _ v

/-- Literal product input boundaries, preserving the last input as the open
unary input. The output of this matrix is the full input register of U. -/
def productInputEmbedding : (n : ℕ) → (Fin n → Bool → R) →
    Matrix (Bits (n+1)) (Bits 1) R
  | 0, _ => 1
  | n+1, E => fun y x => E 0 (y 0) *
      productInputEmbedding n (fun i => E i.succ) (fun i => y i.succ) x

/-- Fully literal circuit interface: a native/circuit matrix U, product input
boundaries, and product output effects yield a nonzero child minor coefficient
array from the same total witness. R may be the complete boundary polynomial
ring, so an optional input state remains symbolic throughout. -/
theorem circuit_minor_coefficients (n : ℕ)
    (U : Matrix (Bits (n+2)) (Bits (n+2)) R)
    (input output : Fin (n+1) → Bool → R) (P : R)
    (h : P * (productOutputContraction (n+1)
      (U * productInputEmbedding (n+1) input) output).det ≠ 0) :
    ∃ rows : Bits 1 → Bits (n+1),
      minorCoefficients
        (rowSlice (U * productInputEmbedding (n+1) input) rows false)
        (rowSlice (U * productInputEmbedding (n+1) input) rows true) ≠ 0 := by
  obtain ⟨rows, hc, _⟩ := extract_nonzero_minor_coefficients n
    (U * productInputEmbedding (n+1) input) output P h
  exact ⟨rows, hc⟩

end AmplitudeNorm.CoherentMeasurementRecovery
