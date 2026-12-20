import AmplitudeNorm.ThreeWireControlRecoveryProjectors
import AmplitudeNorm.CliffordStabilizers

/-! Automatic finite Pauli expansion, with actual Lie coefficient extraction.
The binary Fourier inversion below uses the project's existing character
orthogonality theorem; no basis expansion is supplied as an external premise. -/
noncomputable section
namespace AmplitudeNorm.ThreeWireControlRecovery
open PauliCentralizer PauliAlgebra CliffordStabilizers
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}

def pauliCoefficient (M : QMatrix n) (p : Bits n × Bits n) : ℂ :=
  ((2 : ℂ)^n)⁻¹ * ∑ x, sign p.2 x * M (xorBits p.1 x) x

theorem character_inversion (f : Bits n → ℂ) (x : Bits n) :
    ∑ b, (((2 : ℂ)^n)⁻¹ * ∑ y, sign b y * f y) * sign b x = f x := by
  classical
  calc
    _ = ((2 : ℂ)^n)⁻¹ * ∑ b, ∑ y, f y * (sign b y * sign b x) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      congr 1
      funext b
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ = ((2 : ℂ)^n)⁻¹ * ∑ y, f y * ∑ b, sign b y * sign b x := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = f x := by
      simp_rw [character_orthogonality]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      field_simp

theorem xorBits_eq_iff (a y x : Bits n) : y = xorBits a x ↔ a = xorBits y x := by
  constructor <;> intro h
  · subst y
    funext i
    cases ha : a i <;> cases hx : x i <;> simp [xorBits, ha, hx]
  · subst a
    funext i
    cases hy : y i <;> cases hx : x i <;> simp [xorBits, hy, hx]

/-- Every matrix has its explicit finite tensor-string expansion. -/
theorem pauli_expansion (M : QMatrix n) :
    (∑ p : Bits n × Bits n, pauliCoefficient M p • (X p.1 * Z p.2)) = M := by
  classical
  ext y x
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, XZ_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (xorBits y x)]
  · have hyx : y = xorBits (xorBits y x) x := (xorBits_eq_iff _ _ _).mpr rfl
    simp only [if_pos hyx]
    have h := character_inversion (fun z => M (xorBits (xorBits y x) z) z) x
    have hx : xorBits (xorBits y x) x = y := by
      funext i
      cases hy : y i <;> cases hx : x i <;> simp [xorBits, hy, hx]
    simpa only [pauliCoefficient, hx] using h
  · intro a ha hne
    have hn : y ≠ xorBits a x := fun he => hne ((xorBits_eq_iff _ _ _).mp he)
    simp only [if_neg hn, mul_zero, Finset.sum_const_zero]
  · simp

/-- Automatic extraction from any actual Lie element, with no supplied expansion. -/
theorem pauliCoefficient_mem (H : LieSubalgebra ℝ (QMatrix n))
    (hX : ∀ i, X (siteBit i) ∈ H) (hZ : ∀ i, Z (siteBit i) ∈ H)
    {M : QMatrix n} (hM : M ∈ H) (a b : Bits n) :
    pauliCoefficient M (a,b) • (X a * Z b) ∈ H := by
  apply tensor_coefficient_mem H hX hZ
  simpa only [pauli_expansion] using hM

/-- Active wires of a literal binary tensor string. -/
def pauliSupport (p : Bits n × Bits n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => p.1 i = true ∨ p.2 i = true)

/-- Scalar and one-site directions, expressed intrinsically as a complex span.
Nonmembership is only an algebraic certificate here; deriving it for a native
entangler is a separate normalizer argument, not included in this definition. -/
def localPauliSpace (n : ℕ) : Submodule ℂ (QMatrix n) :=
  Submodule.span ℂ {M | ∃ p : Bits n × Bits n, (pauliSupport p).card ≤ 1 ∧ M = X p.1 * Z p.2}

/-- Automatic nonlocal coefficient certificate. No expansion or witness is
provided by the caller: both are obtained from the matrix itself. -/
theorem exists_nonlocal_coefficient {M : QMatrix n} (hM : M ∉ localPauliSpace n) :
    ∃ p : Bits n × Bits n, 2 ≤ (pauliSupport p).card ∧ pauliCoefficient M p ≠ 0 := by
  classical
  by_contra hn
  apply hM
  rw [← pauli_expansion M]
  apply Submodule.sum_mem
  intro p hp
  by_cases hc : pauliCoefficient M p = 0
  · simp only [hc, zero_smul]
    exact Submodule.zero_mem _
  · have hs : (pauliSupport p).card ≤ 1 := by
      by_contra hs
      exact hn ⟨p, by omega, hc⟩
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨p, hs, rfl⟩

/-- A nonlocal actual Lie element gives an actual extracted nonlocal direction. -/
theorem exists_nonlocal_pauli_mem (H : LieSubalgebra ℝ (QMatrix n))
    (hX : ∀ i, X (siteBit i) ∈ H) (hZ : ∀ i, Z (siteBit i) ∈ H)
    {M : QMatrix n} (hM : M ∈ H) (hnonlocal : M ∉ localPauliSpace n) :
    ∃ p : Bits n × Bits n, 2 ≤ (pauliSupport p).card ∧ pauliCoefficient M p ≠ 0 ∧
      pauliCoefficient M p • (X p.1 * Z p.2) ∈ H := by
  obtain ⟨p, hs, hc⟩ := exists_nonlocal_coefficient hnonlocal
  exact ⟨p, hs, hc, pauliCoefficient_mem H hX hZ hM p.1 p.2⟩

end AmplitudeNorm.ThreeWireControlRecovery
