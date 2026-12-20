import AmplitudeNorm.PauliCentralizer
import AmplitudeNorm.DiagonalFrame

/-! Exact algebra of the paper's literal binary Pauli matrices.
These are finite matrix identities, not a stabilizer simulation assumption. -/
namespace AmplitudeNorm.PauliAlgebra
open PauliCentralizer
variable {n : ℕ}

@[simp] theorem xorBits_comm (a b : Bits n) : xorBits a b = xorBits b a := by
  funext i
  exact Bool.xor_comm _ _

theorem xorBits_assoc (a b c : Bits n) :
    xorBits (xorBits a b) c = xorBits a (xorBits b c) := by
  funext i
  exact Bool.xor_assoc _ _ _

theorem sign_xor_right (b a x : Bits n) : sign b (xorBits a x) = sign b a * sign b x := by
  unfold sign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  cases hb : b i <;> cases ha : a i <;> cases hx : x i <;> simp [xorBits, ha, hx]

theorem sign_xor_left (a b x : Bits n) : sign (xorBits a b) x = sign a x * sign b x := by
  unfold sign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  cases ha : a i <;> cases hb : b i <;> cases hx : x i <;> simp [xorBits, ha, hb]

theorem sign_sq (a b : Bits n) : sign a b * sign a b = 1 := by
  rw [← sign_xor_left]
  have h : xorBits a a = fun _ => false := by
    funext i; cases ha : a i <;> simp [xorBits, ha]
  simp [h, sign]

theorem sign_eq_one_or_neg_one (a b : Bits n) : sign a b = 1 ∨ sign a b = -1 := by
  have h := sign_sq a b
  have he : (sign a b - 1) * (sign a b + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp he with he | he
  · exact Or.inl (sub_eq_zero.mp he)
  · exact Or.inr (eq_neg_of_add_eq_zero_left he)

theorem X_xor (a b : Bits n) : X a * X b = X (xorBits a b) := by
  ext y x
  rw [mul_X]
  simp only [X_apply, xorBits_assoc]

theorem Z_xor (a b : Bits n) : Z a * Z b = Z (xorBits a b) := by
  classical
  ext y x
  rw [Z_mul]
  simp only [Z_apply, sign_xor_left]
  by_cases h : y = x <;> simp [h]

theorem XZ_apply (a b : Bits n) (y x : Bits n) :
    (X a * Z b) y x = if y = xorBits a x then sign b x else 0 := by
  rw [mul_Z]
  simp only [X_apply]
  split <;> simp_all

theorem pauli_eq_XZ (a b : Bits n) (k : Fin 4) :
    pauliMatrix a b k = (Complex.I ^ k.val) • (X a * Z b) := by
  classical
  ext y x
  simp only [Matrix.smul_apply, smul_eq_mul, XZ_apply]
  change Complex.I ^ k.val * sign b x * (if y = xorBits a x then 1 else 0) =
    Complex.I ^ k.val * (if y = xorBits a x then sign b x else 0)
  split_ifs <;> simp_all

theorem ZX_commute (a b : Bits n) : Z b * X a = sign b a • (X a * Z b) := by
  classical
  ext y x
  rw [Z_mul, X_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, XZ_apply]
  by_cases h : y = xorBits a x
  · simp only [h, ite_true, mul_one, sign_xor_right]
  · simp [h]

theorem XZ_mul (a b c d : Bits n) :
    (X a * Z b) * (X c * Z d) =
      sign b c • (X (xorBits a c) * Z (xorBits b d)) := by
  calc
    _ = X a * (Z b * X c) * Z d := by simp only [Matrix.mul_assoc]
    _ = sign b c • (X a * X c * (Z b * Z d)) := by
      rw [ZX_commute, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [X_xor, Z_xor]

theorem I_four : Complex.I ^ 4 = 1 := by norm_num [pow_succ, Complex.I_mul_I]

theorem isPauli_Ipow_XZ (a b : Bits n) (k : ℕ) :
    IsPauli ((Complex.I ^ k) • (X a * Z b)) := by
  refine ⟨a,b,⟨k % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
  rw [pauli_eq_XZ]
  exact congrArg (fun z : ℂ => z • (X a * Z b)) (pow_eq_pow_mod k I_four)

theorem mul_isPauli {P Q : QMatrix n} (hP : IsPauli P) (hQ : IsPauli Q) :
    IsPauli (P * Q) := by
  obtain ⟨a,b,k,rfl⟩ := hP
  obtain ⟨c,d,l,rfl⟩ := hQ
  rw [pauli_eq_XZ, pauli_eq_XZ, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    XZ_mul, smul_smul]
  rcases sign_eq_one_or_neg_one b c with h | h
  · rw [h, mul_one, ← pow_add]
    exact isPauli_Ipow_XZ _ _ _
  · rw [h, ← Complex.I_sq, ← pow_add, ← pow_add]
    exact isPauli_Ipow_XZ _ _ _

theorem X_star (a : Bits n) : (X a).conjTranspose = X a := by
  classical
  ext y x
  simp only [Matrix.conjTranspose_apply, X_apply]
  have h : x = xorBits a y ↔ y = xorBits a x := by
    constructor <;> intro he
    · simpa using congrArg (xorBits a) he.symm
    · simpa using congrArg (xorBits a) he.symm
  simp [h]

theorem Z_star (b : Bits n) : (Z b).conjTranspose = Z b := by
  classical
  ext y x
  simp only [Matrix.conjTranspose_apply, Z_apply]
  by_cases h : y = x
  · subst y
    rcases sign_eq_one_or_neg_one b x with hs | hs <;> simp [hs]
  · simp [h, Ne.symm h]

theorem star_Ipow (k : Fin 4) : ∃ l : Fin 4, star (Complex.I ^ k.val) = Complex.I ^ l.val := by
  refine ⟨⟨(4-k.val) % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
  fin_cases k <;> norm_num [pow_succ, Complex.I_mul_I]

theorem conjTranspose_isPauli {P : QMatrix n} (hP : IsPauli P) :
    IsPauli P.conjTranspose := by
  obtain ⟨a,b,k,rfl⟩ := hP
  rw [pauli_eq_XZ, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, X_star, Z_star]
  obtain ⟨l,hl⟩ := star_Ipow k
  rw [hl, ZX_commute, smul_smul]
  rcases sign_eq_one_or_neg_one b a with h | h
  · rw [h, mul_one]
    exact isPauli_Ipow_XZ _ _ _
  · rw [h, ← Complex.I_sq, ← pow_add]
    exact isPauli_Ipow_XZ _ _ _

@[simp] theorem X_zero : X (fun _ : Fin n => false) = 1 := by
  classical
  ext y x
  simp [X_apply, Matrix.one_apply]

@[simp] theorem Z_zero : Z (fun _ : Fin n => false) = 1 := by
  classical
  ext y x
  simp [Z_apply, sign, Matrix.one_apply]

theorem X_mul_self (a : Bits n) : X a * X a = 1 := by
  rw [X_xor]
  have h : xorBits a a = fun _ => false := by funext i; cases h : a i <;> simp [xorBits, h]
  rw [h, X_zero]

theorem Z_mul_self (b : Bits n) : Z b * Z b = 1 := by
  rw [Z_xor]
  have h : xorBits b b = fun _ => false := by funext i; cases h : b i <;> simp [xorBits, h]
  rw [h, Z_zero]

theorem Ipow_unit (k : ℕ) : star (Complex.I ^ k) * Complex.I ^ k = 1 := by
  change (starRingEnd ℂ) (Complex.I ^ k) * Complex.I ^ k = 1
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  simp

theorem left_unitary {P : QMatrix n} (hP : IsPauli P) : P.conjTranspose * P = 1 := by
  obtain ⟨a,b,k,rfl⟩ := hP
  rw [pauli_eq_XZ, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, X_star, Z_star,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Ipow_unit, one_smul]
  calc
    _ = Z b * (X a * X a) * Z b := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [X_mul_self, Matrix.mul_one, Z_mul_self]

theorem right_unitary {P : QMatrix n} (hP : IsPauli P) : P * P.conjTranspose = 1 := by
  have h := left_unitary (conjTranspose_isPauli hP)
  simpa using h

/-- A Pauli fixed-state equation gives a literal translation/phase rule. -/
theorem fixed_state_amplitude (a b : Bits n) (k : Fin 4) (v : Bits n → ℂ)
    (hv : (pauliMatrix a b k).mulVec v = v) (x : Bits n) :
    v (xorBits a x) = (Complex.I ^ k.val * sign b x) * v x := by
  classical
  have h := congrFun hv (xorBits a x)
  simp only [Matrix.mulVec, dotProduct, pauliMatrix] at h
  rw [Finset.sum_eq_single x] at h
  · change (Complex.I ^ k.val * sign b x * (if xorBits a x = xorBits a x then 1 else 0)) * v x =
      v (xorBits a x) at h
    simpa only [ite_true, mul_one, mul_assoc] using h.symm
  · intro y hy hne
    have hx : xorBits a x ≠ xorBits a y := by
      intro he
      have he' := congrArg (xorBits a) he
      simp only [xorBits_self] at he'
      exact hne he'.symm
    change (Complex.I ^ k.val * sign b y * (if xorBits a x = xorBits a y then 1 else 0)) * v y = 0
    simp [hx]
  · simp

/-- Translating a stabilized state by a Pauli's X-label preserves magnitudes. -/
theorem fixed_state_norm (a b : Bits n) (k : Fin 4) (v : Bits n → ℂ)
    (hv : (pauliMatrix a b k).mulVec v = v) (x : Bits n) :
    ‖v (xorBits a x)‖ = ‖v x‖ := by
  rw [fixed_state_amplitude a b k v hv, norm_mul, norm_mul]
  rcases sign_eq_one_or_neg_one b x with h | h <;> simp [h]

end AmplitudeNorm.PauliAlgebra
