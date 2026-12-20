import AmplitudeNorm.CliffordStabilizers
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.RingTheory.Algebraic.Integral

/-! Algebraicity of literal Clifford matrices with algebraic determinant.
This removes the arbitrary global phase using the determinant, without a
stabilizer simulation assumption or real-closed-field transfer. -/
noncomputable section
namespace AmplitudeNorm.CliffordAlgebraic
open PauliCentralizer PauliAlgebra CliffordStabilizers
variable {n : ℕ}

theorem algebraic_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ s, IsAlgebraic ℚ (f i)) : IsAlgebraic ℚ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun i hi => h i (by simp [hi])))

theorem algebraic_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ s, IsAlgebraic ℚ (f i)) : IsAlgebraic ℚ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih (fun i hi => h i (by simp [hi])))

theorem algebraic_div {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    IsAlgebraic ℚ (a / b) := by
  rw [div_eq_mul_inv]
  exact ha.mul (IsAlgebraic.inv_iff.mpr hb)

theorem sign_algebraic (a b : Bits n) : IsAlgebraic ℚ (sign a b) := by
  rcases sign_eq_one_or_neg_one a b with h | h
  · rw [h]; exact isAlgebraic_one
  · rw [h]; exact isAlgebraic_one.neg

theorem pauli_entry_algebraic {P : QMatrix n} (hP : IsPauli P) (y x : Bits n) :
    IsAlgebraic ℚ (P y x) := by
  obtain ⟨a,b,k,rfl⟩ := hP
  rw [pauli_eq_XZ]
  simp only [Matrix.smul_apply, smul_eq_mul, XZ_apply]
  split_ifs
  · exact ((Complex.isIntegral_I ℚ).isAlgebraic.pow _).mul (sign_algebraic _ _)
  · simpa using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ))

/-- Every entry of the density matrix of a Clifford column is algebraic. -/
theorem column_product_algebraic (U : QMatrix n) (hU : IsClifford U) (x y z : Bits n) :
    IsAlgebraic ℚ (U y x * star (U z x)) := by
  have he := congrArg (fun M : QMatrix n => M y z) (stabilizer_projector U x)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    conjugate_basisProjector] at he
  have hs : IsAlgebraic ℚ (∑ b : Bits n, sign b x * (U * Z b * U.conjTranspose) y z) :=
    algebraic_sum _ _ (fun b _ => (sign_algebraic b x).mul
      (pauli_entry_algebraic (hU.1 _ (Z_isPauli b)) y z))
  have ht : IsAlgebraic ℚ ((2 : ℂ)^n) :=
    by
      convert ((isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ)).add isAlgebraic_one).pow n using 1 <;> norm_num
  have hn : (2 : ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [he] at hs
  convert algebraic_div hs ht using 1 <;> field_simp

/-- Pauli translations connect distinct input columns. -/
theorem column_translate (U : QMatrix n) (hu : U.conjTranspose * U = 1)
    (x w : Bits n) :
    (U * X (xorBits x w) * U.conjTranspose) * U = U * X (xorBits x w) := by
  simp only [Matrix.mul_assoc, hu, Matrix.mul_one]

/-- All pairs of Clifford matrix entries have algebraic phase-cancelled products. -/
theorem entry_product_algebraic (U : QMatrix n) (hu : U.conjTranspose * U = 1)
    (hU : IsClifford U) (x w y z : Bits n) :
    IsAlgebraic ℚ (U y x * star (U z w)) := by
  let P := U * X (xorBits x w) * U.conjTranspose
  have hp : IsPauli P := hU.1 _ (X_isPauli _)
  have hx : xorBits (xorBits x w) w = x := by
    funext i
    cases hx : x i <;> cases hw : w i <;> simp [xorBits, hx, hw]
  have he := congrArg (fun M : QMatrix n => M y w) (column_translate U hu x w)
  rw [mul_X, hx] at he
  change (P * U) y w = U y x at he
  rw [← he, Matrix.mul_apply, Finset.sum_mul]
  apply algebraic_sum
  intro j hj
  rw [mul_assoc]
  exact (pauli_entry_algebraic hp y j).mul (column_product_algebraic U hU w j z)

theorem determinant_algebraic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : ∀ i j, IsAlgebraic ℚ (A i j)) : IsAlgebraic ℚ A.det := by
  rw [Matrix.det_apply]
  apply algebraic_sum
  intro σ hσ
  simpa only [Units.smul_def] using
    (algebraic_prod Finset.univ (fun i => A (σ i) i) (fun i _ => hA _ _)).zsmul
      (↑(Equiv.Perm.sign σ) : ℤ)

/-- An algebraic determinant pins down the otherwise arbitrary Clifford phase. -/
theorem entries_algebraic_of_det (U : QMatrix n) (hu : U.conjTranspose * U = 1)
    (hU : IsClifford U) (hd : IsAlgebraic ℚ U.det) :
    ∀ y x, IsAlgebraic ℚ (U y x) := by
  classical
  have hdet : U.det ≠ 0 := by
    have h := congrArg Matrix.det hu
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact right_ne_zero_of_mul_eq_one h
  obtain ⟨w,z,hc⟩ : ∃ w z, U z w ≠ 0 := by
    by_contra h
    push_neg at h
    have hz : U = 0 := by ext y x; exact h x y
    simpa [hz] using hdet
  let V : QMatrix n := star (U z w) • U
  have hV : ∀ y x, IsAlgebraic ℚ (V y x) := by
    intro y x
    simpa [V, mul_comm] using entry_product_algebraic U hu hU x w y z
  have hpow : IsAlgebraic ℚ ((star (U z w)) ^ Fintype.card (Bits n)) := by
    have hv := determinant_algebraic V hV
    have he : V.det = (star (U z w)) ^ Fintype.card (Bits n) * U.det := Matrix.det_smul _ _
    rw [he] at hv
    convert algebraic_div hv hd using 1 <;> field_simp
  have hcAlg : IsAlgebraic ℚ (star (U z w)) :=
    IsAlgebraic.of_pow (Fintype.card_pos) hpow
  intro y x
  have hs := entry_product_algebraic U hu hU x w y z
  have hstar : star (U z w) ≠ 0 := star_ne_zero.mpr hc
  convert algebraic_div hs hcAlg using 1 <;> field_simp

end AmplitudeNorm.CliffordAlgebraic
