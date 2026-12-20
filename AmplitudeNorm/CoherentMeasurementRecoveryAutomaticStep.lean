import AmplitudeNorm.CoherentMeasurementRecoverySubstitution

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_minorCoefficients (φ : R →+* S) (A B : Matrix (Fin 2) (Fin 2) R) (i : Fin 3) :
    φ (minorCoefficients A B i) = minorCoefficients (A.map φ) (B.map φ) i := by
  fin_cases i <;> simp [minorCoefficients, Matrix.det_fin_two]

theorem rowSlice_map (φ : R →+* S) {n : ℕ}
    (A : Matrix (Bits (n+2)) (Bits 1) R) (rows : Bits 1 → Bits (n+1)) (b : Bool) :
    rowSlice (A.map φ) rows b = (rowSlice A rows b).map φ := rfl

variable {σ : Type*}

/-- Nonzero final symbolic determinant yields a minor coefficient array over
ONLY the untouched variables, not over the future measurement variables. -/
theorem extract_base_minor_coefficients (n : ℕ)
    (A : Matrix (Bits (n+2)) (Bits 1) (MvPolynomial σ ℂ))
    (hd : (formalOutput (n+1) A).det ≠ 0) :
    ∃ rows : Bits 1 → Bits (n+1),
      minorCoefficients (rowSlice A rows false) (rowSlice A rows true) ≠ 0 := by
  obtain ⟨rows, hc, _⟩ := extract_nonzero_minor_coefficients n (A.map (baseLift (n+1)))
    (fun i b => X (boundaryVariable (σ := σ) (n+1) i b)) 1 (by simpa [formalOutput] using hd)
  refine ⟨rows, ?_⟩
  intro hz
  apply hc
  funext i
  rw [rowSlice_map, rowSlice_map, ← map_minorCoefficients, hz]
  exact map_zero _

/-- The selected residual polynomial is precisely the literal child minor. -/
theorem residual_minor_eq {n : ℕ}
    (A : Matrix (Bits (n+2)) (Bits 1) (MvPolynomial σ ℂ))
    (rows : Bits 1 → Bits (n+1)) (v : ℂ × ℂ) :
    residualBinaryForm 2 (minorCoefficients (rowSlice A rows false) (rowSlice A rows true)) v =
      ((pinRows A (fun b => C (if b then v.2 else v.1))).submatrix rows id).det := by
  rw [pinRows_minor_eq_pencil, det_pencil_coefficients]
  simp [residualBinaryForm, Fin.sum_univ_succ, map_mul, map_pow]
  ring

/-- Automatically choose the next physical ray: both child minors and the
original total witness remain nonzero polynomials. No certificate is supplied. -/
theorem select_automatic_step {G : Library} (Q : RaySupply G) (n : ℕ)
    (A : Matrix (Bits (n+2)) (Bits 1) (MvPolynomial σ ℂ))
    (H : MvPolynomial (BoundaryVariables σ (n+1)) ℂ) (d : Fin (n+1) → ℕ)
    (hh : BoundaryHomogeneous (n+1) H d) (hH : H ≠ 0)
    (hdiv : (formalOutput (n+1) A).det ∣ H) :
    ∃ v ∈ Q.rays, ∃ rows : Bits 1 → Bits (n+1),
      ((pinRows A (fun b => C (if b then v.2 else v.1))).submatrix rows id).det ≠ 0 ∧
      ((pinRows A (fun b => C (if b then (Q.partner v).2 else (Q.partner v).1))).submatrix rows id).det ≠ 0 ∧
      specializePair H v ≠ 0 ∧
      (formalOutput n (pinRows A (fun b => C (if b then v.2 else v.1)))).det ∣ specializePair H v := by
  have hd : (formalOutput (n+1) A).det ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hdiv
    exact hH hdiv
  obtain ⟨rows, hc⟩ := extract_base_minor_coefficients n A hd
  have hh0 : ∀ a ∈ H.support, a (Sum.inl false) + a (Sum.inl true) = d 0 := by
    intro a ha
    simpa [boundaryVariable, BoundaryVariables, Fin.cases_zero] using hh a ha 0
  obtain ⟨v, hv, hov, h0, h1, hW⟩ := exists_pair_avoiding Q.rays Q.infinite
    Q.partner Q.injective Q.closed _ _
    (finite_zero_residual_polynomials Q.rays Q.nonzero Q.distinct 2 _ hc)
    (finite_zero_specializePair Q.rays Q.nonzero Q.distinct H (d 0) hh0 hH)
  refine ⟨v, hv, rows, ?_, ?_, ?_, ?_⟩
  · rw [← residual_minor_eq]
    exact fun h => h0 ⟨hv, h⟩
  · rw [← residual_minor_eq]
    exact fun h => h1 ⟨hov, h⟩
  · exact fun h => hW ⟨hv, h⟩
  · have hs := map_dvd (specializePairHom v) hdiv
    change specializePair (formalOutput (n+1) A).det v ∣ specializePair H v at hs
    rwa [specialize_formalOutput_det] at hs

end AmplitudeNorm.CoherentMeasurementRecovery
