import AmplitudeNorm.CliffordStabilizers

/-!
# Pauli operators connecting two nonzero entries of a Clifford matrix

Expand the matrix unit with row `w` and column `x` as a translated sum of
diagonal Paulis. After conjugation by the Clifford matrix, the selected
output entry is nonzero, so at least one summand connects both pairs.
-/

namespace AmplitudeNorm.NoFilter
open PauliCentralizer PauliAlgebra CliffordStabilizers

private theorem translated_projector {n : ℕ} (U : QMatrix n) (a x z y : Bits n) :
    (U * X a * basisProjector x * U.conjTranspose) z y =
      U z (xorBits a x) * star (U y x) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [mul_basisProjector, ite_eq_left rfl, mul_X, Matrix.conjTranspose_apply]
  · intro j _ hj
    rw [mul_basisProjector, ite_eq_right hj, zero_mul]
  · simp

/-- A Pauli and its Clifford conjugate transport the two input and output
indices simultaneously. -/
theorem paired_paulis {n : ℕ} (U : QMatrix n) (hl : U.conjTranspose * U = 1)
    (_hr : U * U.conjTranspose = 1) (hc : IsClifford U) (y x z w : Bits n)
    (ha : U y x ≠ 0) (hb : U z w ≠ 0) :
    ∃ P Q : QMatrix n, IsPauli P ∧ IsPauli Q ∧ Q * U = U * P ∧ P w x ≠ 0 ∧ Q z y ≠ 0 := by
  let a := xorBits x w
  have hx : xorBits a x = w := by rw [xorBits_comm, show a = xorBits x w from rfl, xorBits_self]
  have h := congrArg (fun M : QMatrix n => (U * X a * M * U.conjTranspose) z y)
    (pauli_projector x)
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, translated_projector, hx] at h
  obtain ⟨b, hq⟩ : ∃ b : Bits n, (U * X a * Z b * U.conjTranspose) z y ≠ 0 := by
    by_contra! hz
    simp only [hz, mul_zero, Finset.sum_const_zero] at h
    exact (mul_ne_zero (pow_ne_zero n (by norm_num)) (mul_ne_zero hb (star_ne_zero.mpr ha))) h.symm
  let P := X a * Z b
  have hp : IsPauli P := mul_isPauli (X_isPauli a) (Z_isPauli b)
  refine ⟨P, U * P * U.conjTranspose, hp, hc.1 _ hp, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_assoc, hl, Matrix.mul_one]
  · rw [show P = X a * Z b from rfl, XZ_apply, ite_eq_left hx.symm]
    exact left_ne_zero_of_mul_eq_one (sign_sq b x)
  · rwa [show P = X a * Z b from rfl, ← Matrix.mul_assoc]

private theorem pauli_support {n : ℕ} {a b y x : Bits n} {k : Fin 4}
    (h : pauliMatrix a b k y x ≠ 0) : y = xorBits a x := by
  by_contra he
  rw [pauli_eq_XZ, Matrix.smul_apply, XZ_apply, ite_eq_right he, smul_zero] at h
  exact h rfl

private theorem phase_norm {n : ℕ} (k : Fin 4) (b x : Bits n) :
    ‖Complex.I ^ k.val * sign b x‖ = 1 := by
  rcases sign_eq_one_or_neg_one b x with h | h <;> simp [h]

private theorem entry_transport {n : ℕ} {U : QMatrix n} {a b c d : Bits n} {k l : Fin 4}
    (h : pauliMatrix c d l * U = U * pauliMatrix a b k) (y x : Bits n) :
    (Complex.I ^ l.val * sign d y) * U y x =
      (Complex.I ^ k.val * sign b x) * U (xorBits c y) (xorBits a x) := by
  have ht := congrArg (fun M : QMatrix n => M (xorBits c y) x) h
  rw [pauli_eq_XZ, pauli_eq_XZ, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.mul_assoc, X_mul, xorBits_self,
    Z_mul, ← Matrix.mul_assoc, mul_Z, mul_X] at ht
  simpa only [mul_assoc, mul_comm, mul_left_comm] using ht

/-- All nonzero entries of a Clifford matrix have the same magnitude. -/
theorem clifford_flat {n : ℕ} (U : QMatrix n) (hl : U.conjTranspose * U = 1)
    (hr : U * U.conjTranspose = 1) (hc : IsClifford U) (y x z w : Bits n)
    (ha : U y x ≠ 0) (hb : U z w ≠ 0) : ‖U y x‖ = ‖U z w‖ := by
  obtain ⟨_, _, ⟨a, b, k, rfl⟩, ⟨c, d, l, rfl⟩, h, hp, hq⟩ :=
    paired_paulis U hl hr hc y x z w ha hb
  have he := congrArg norm (entry_transport h y x)
  rw [← pauli_support hp, ← pauli_support hq, norm_mul, phase_norm, one_mul,
    norm_mul, phase_norm, one_mul] at he
  exact he

/-- When two entries in one row are nonzero, the ratios in those two
columns agree up to sign on every row, in cross-multiplied form. -/
theorem clifford_rectangle {n : ℕ} (U : QMatrix n) (hl : U.conjTranspose * U = 1)
    (hr : U * U.conjTranspose = 1) (hc : IsClifford U) (y x z w : Bits n)
    (ha : U y x ≠ 0) (hb : U y w ≠ 0) :
    U y x * U z w = U y w * U z x ∨ U y x * U z w = -(U y w * U z x) := by
  obtain ⟨_, _, ⟨a, b, k, rfl⟩, ⟨c, d, l, rfl⟩, h, hp, hq⟩ :=
    paired_paulis U hl hr hc y x y w ha hb
  have hfix : ∀ r : Bits n, xorBits c r = r := by
    intro r
    funext j
    have hj := congrFun (pauli_support hq) j
    cases hcj : c j <;> cases hyj : y j <;> simp [xorBits, hcj, hyj] at hj ⊢
  have hy := entry_transport h y x
  have hz := entry_transport h z x
  rw [hfix, ← pauli_support hp] at hy hz
  have hn : Complex.I ^ k.val * sign b x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [phase_norm]; norm_num)
  have hs : sign d z = sign d y ∨ sign d z = -sign d y := by
    rcases sign_eq_one_or_neg_one d y with hy | hy <;>
      rcases sign_eq_one_or_neg_one d z with hz | hz <;> simp [hy, hz]
  rcases hs with hs | hs
  · left
    apply mul_left_cancel₀ hn
    rw [hs] at hz
    linear_combination U z x * hy - U y x * hz
  · right
    apply mul_left_cancel₀ hn
    rw [hs] at hz
    linear_combination -(U z x) * hy - U y x * hz

end AmplitudeNorm.NoFilter
