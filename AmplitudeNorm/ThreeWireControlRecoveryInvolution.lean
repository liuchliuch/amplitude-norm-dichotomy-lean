import AmplitudeNorm.ThreeWireControlRecoveryControl

/-! Locality rigidity of involutions. The key two-block calculation is purely
algebraic: a traceless binary local term plus a complementary local term cannot
square to identity unless one term vanishes. -/
noncomputable section
namespace AmplitudeNorm.ThreeWireControlRecovery
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

def traceBinary (M : Matrix (Bool × α) (Bool × α) ℂ) : Matrix α α ℂ :=
  fun s t => ∑ b : Bool, M (b,s) (b,t)

@[simp] theorem traceBinary_add (M N : Matrix (Bool × α) (Bool × α) ℂ) :
    traceBinary (M+N) = traceBinary M + traceBinary N := by
  ext s t
  simp [traceBinary, Finset.sum_add_distrib]

@[simp] theorem traceBinary_kronecker (A : Matrix Bool Bool ℂ) (B : Matrix α α ℂ) :
    traceBinary (Matrix.kronecker A B) = Matrix.trace A • B := by
  ext s t
  simp only [traceBinary, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Finset.sum_mul]

@[simp] theorem traceBinary_smul (c : ℂ) (M : Matrix (Bool × α) (Bool × α) ℂ) :
    traceBinary (c • M) = c • traceBinary M := by
  ext s t
  simp [traceBinary, mul_add]

@[simp] theorem traceBinary_one : traceBinary (1 : Matrix (Bool × α) (Bool × α) ℂ) =
    (2 : ℂ) • (1 : Matrix α α ℂ) := by
  ext s t
  by_cases h : s = t <;> simp [traceBinary, Matrix.one_apply, h]

/-- Every traceless binary matrix has scalar square. No Hermitian premise is
required; the nilpotent case is included. -/
theorem binary_traceless_square (A : Matrix Bool Bool ℂ) (ht : Matrix.trace A = 0) :
    A*A = (A false false * A false false + A false true * A true false) • (1 : Matrix Bool Bool ℂ) := by
  have htt : A true true = -A false false := by
    have h : A true true + A false false = 0 := by simpa [Matrix.trace, Fintype.sum_bool] using ht
    exact eq_neg_of_add_eq_zero_left h
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply, htt] <;> ring

theorem kronecker_product (A C : Matrix Bool Bool ℂ) (B D : Matrix α α ℂ) :
    Matrix.kronecker A B * Matrix.kronecker C D = Matrix.kronecker (A*C) (B*D) :=
  (Matrix.mul_kronecker_mul A C B D).symm

theorem binary_local_sum_square (A : Matrix Bool Bool ℂ) (B : Matrix α α ℂ)
    (ht : Matrix.trace A = 0) :
    (Matrix.kronecker A (1 : Matrix α α ℂ) + Matrix.kronecker (1 : Matrix Bool Bool ℂ) B) ^ 2 =
      Matrix.kronecker (1 : Matrix Bool Bool ℂ)
        (B*B + (A false false * A false false + A false true * A true false) • (1 : Matrix α α ℂ)) +
      (2 : ℂ) • Matrix.kronecker A B := by
  rw [pow_two]
  simp only [Matrix.add_mul, Matrix.mul_add, kronecker_product, Matrix.mul_one, Matrix.one_mul,
    binary_traceless_square A ht]
  ext ⟨a,s⟩ ⟨b,t⟩
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- Rigidity underlying the native-entangler nonlocal witness: a traceless
one-qubit term in a local involution excludes every complementary term. -/
theorem local_involution_split (A : Matrix Bool Bool ℂ) (B : Matrix α α ℂ)
    (ht : Matrix.trace A = 0)
    (hsq : (Matrix.kronecker A (1 : Matrix α α ℂ) +
      Matrix.kronecker (1 : Matrix Bool Bool ℂ) B)^2 = 1) :
    A = 0 ∨ B = 0 := by
  let q : ℂ := A false false * A false false + A false true * A true false
  have he : Matrix.kronecker (1 : Matrix Bool Bool ℂ) (B*B + q • (1 : Matrix α α ℂ)) +
      (2 : ℂ) • Matrix.kronecker A B = 1 := by
    simpa only [q, binary_local_sum_square A B ht] using hsq
  have htrace := congrArg traceBinary he
  have htone : Matrix.trace (1 : Matrix Bool Bool ℂ) = 2 := by simp [Matrix.trace]
  simp only [traceBinary_add, traceBinary_smul, traceBinary_kronecker, ht, htone,
    zero_smul, smul_zero, add_zero, traceBinary_one] at htrace
  have hc : B*B + q • (1 : Matrix α α ℂ) = 1 := by
    ext s t
    have h := congrArg (fun M : Matrix α α ℂ => M s t) htrace
    change (2 : ℂ) * (B*B + q • (1 : Matrix α α ℂ)) s t = 2 * (1 : Matrix α α ℂ) s t at h
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h
  have hkone : Matrix.kronecker (1 : Matrix Bool Bool ℂ) (1 : Matrix α α ℂ) = 1 := by
    ext ⟨a,s⟩ ⟨b,t⟩
    by_cases hab : a = b <;> by_cases hst : s = t <;>
      simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, hab, hst]
  rw [hc, hkone] at he
  have hk : Matrix.kronecker A B = 0 := by
    have hh : (2 : ℂ) • Matrix.kronecker A B = 0 := add_left_cancel (he.trans (add_zero 1).symm)
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  by_cases hA : A = 0
  · exact Or.inl hA
  · right
    obtain ⟨a,b,hab⟩ : ∃ a b, A a b ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hA (by ext a b; exact hn a b)
    ext s t
    have h := congrArg (fun M : Matrix (Bool × α) (Bool × α) ℂ => M (a,s) (b,t)) hk
    change A a b * B s t = 0 at h
    exact (mul_eq_zero.mp h).resolve_left hab

end AmplitudeNorm.ThreeWireControlRecovery
