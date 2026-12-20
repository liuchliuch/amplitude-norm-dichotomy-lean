import AmplitudeNorm.CompactRecoveryStateInduction

/-! Literal Choi-vector and Pauli tensor coordinates. No cup availability or
frame-change gate is assumed in these linear-algebra identities. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer PauliCentralizer PauliAlgebra CircuitTensor GadgetTensor CompactUnary
variable {m n : ℕ}

def choiVector (U : QMatrix n) : Bits (n+n) → ℂ :=
  fun x => U (x ∘ left n n) (x ∘ right n n)

theorem choiVector_injective : Function.Injective (choiVector : QMatrix n → Bits (n+n) → ℂ) := by
  intro A B he
  ext y x
  have h := congrFun he (join y x)
  simpa only [choiVector, join_left, join_right] using h

theorem tensor_choi_action (B A U : QMatrix n) :
    (matrixTensor B A).mulVec (choiVector U) = choiVector (B*U*A.transpose) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, matrixTensor, choiVector]
  rw [sum_bits_join]
  simp only [join_left, join_right, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem tensor_fixes_choi_iff (B A U : QMatrix n) :
    (matrixTensor B A).mulVec (choiVector U) = choiVector U ↔ B*U*A.transpose = U := by
  rw [tensor_choi_action]
  exact choiVector_injective.eq_iff

theorem sign_split (b x : Bits (m+n)) :
    sign b x = sign (b ∘ left m n) (x ∘ left m n) *
      sign (b ∘ right m n) (x ∘ right m n) := by
  unfold sign
  rw [Fin.prod_univ_add]
  rfl

theorem bits_eq_split (x y : Bits (m+n)) : x = y ↔
    x ∘ left m n = y ∘ left m n ∧ x ∘ right m n = y ∘ right m n := by
  constructor
  · intro h; subst y; exact ⟨rfl,rfl⟩
  · rintro ⟨hl,hr⟩; exact bits_ext hl hr

/-- All Pauli phase is assigned to the output block. The input block is
the canonical real XZ representative, which has precisely two bit labels. -/
theorem pauli_tensor_split (a b : Bits (m+n)) (k : Fin 4) :
    pauliMatrix a b k = matrixTensor
      (pauliMatrix (a ∘ left m n) (b ∘ left m n) k)
      (pauliMatrix (a ∘ right m n) (b ∘ right m n) 0) := by
  classical
  ext y x
  simp only [matrixTensor, pauli_eq_XZ, Matrix.smul_apply, smul_eq_mul, XZ_apply,
    Fin.val_zero, pow_zero, one_mul]
  have hl : xorBits a x ∘ left m n = xorBits (a ∘ left m n) (x ∘ left m n) := rfl
  have hr : xorBits a x ∘ right m n = xorBits (a ∘ right m n) (x ∘ right m n) := rfl
  simp only [bits_eq_split y (xorBits a x), hl, hr, sign_split b x]
  split_ifs <;> simp_all <;> ring

/-- Canonical real Pauli representatives are orthogonal matrices. -/
theorem canonical_pauli_transpose_inverse (a b : Bits n) :
    (pauliMatrix a b 0).transpose * pauliMatrix a b 0 = 1 := by
  have he : (pauliMatrix a b 0).transpose = (pauliMatrix a b 0).conjTranspose := by
    ext y x
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, pauli_eq_XZ,
      Fin.val_zero, pow_zero, one_smul, XZ_apply]
    split_ifs
    · rcases sign_eq_one_or_neg_one b y with h | h <;> simp [h]
    · simp
  rw [he]
  exact left_unitary ⟨a,b,0,rfl⟩

/-- A fixed Choi vector with canonical input Pauli determines the output
Pauli exactly as conjugation by U. -/
theorem choi_extract_conjugate (U B : QMatrix n) (a b : Bits n)
    (hUr : U * U.conjTranspose = 1)
    (hfix : (matrixTensor B (pauliMatrix a b 0)).mulVec (choiVector U) = choiVector U) :
    B = U * pauliMatrix a b 0 * U.conjTranspose := by
  have h := (tensor_fixes_choi_iff B _ U).mp hfix
  have he := congrArg (fun M : QMatrix n => M * pauliMatrix a b 0 * U.conjTranspose) h
  simpa only [Matrix.mul_assoc, canonical_pauli_transpose_inverse, Matrix.one_mul,
    hUr, Matrix.mul_one] using he

end AmplitudeNorm.CompactRecovery
