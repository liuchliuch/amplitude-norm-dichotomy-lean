import AmplitudeNorm.PauliAlgebra

/-! Literal stabilizer equations and character orthogonality for Clifford columns.
No Gaussian-elimination algorithm or complexity theorem is assumed here. -/
noncomputable section
namespace AmplitudeNorm.CliffordStabilizers
open PauliCentralizer PauliAlgebra
variable {n : ℕ}

theorem phase_isPauli (j : ℕ) {P : QMatrix n} (hP : IsPauli P) :
    IsPauli ((Complex.I ^ j) • P) := by
  obtain ⟨a,b,k,rfl⟩ := hP
  rw [pauli_eq_XZ, smul_smul, ← pow_add]
  exact isPauli_Ipow_XZ _ _ _

theorem sign_isPauli (a b : Bits n) {P : QMatrix n} (hP : IsPauli P) :
    IsPauli (sign a b • P) := by
  rcases sign_eq_one_or_neg_one a b with h | h
  · simpa [h] using hP
  · rw [h, ← Complex.I_sq]
    exact phase_isPauli 2 hP

theorem conjugate_Z_column (U : QMatrix n) (hu : U.conjTranspose * U = 1)
    (b x : Bits n) :
    (U * Z b * U.conjTranspose).mulVec (fun y => U y x) = sign b x • (fun y => U y x) := by
  have he : (U * Z b * U.conjTranspose) * U = U * Z b := by
    simp only [Matrix.mul_assoc, hu, Matrix.mul_one]
  funext y
  have hy := congrArg (fun M : QMatrix n => M y x) he
  change ((U * Z b * U.conjTranspose) * U) y x = sign b x * U y x
  rw [he, mul_Z, mul_comm]

/-- Every original Clifford column has its concrete commuting Pauli eigenfamily. -/
theorem column_stabilizers (U : QMatrix n) (hu : U.conjTranspose * U = 1)
    (hU : IsClifford U) (x b : Bits n) :
    IsPauli (sign b x • (U * Z b * U.conjTranspose)) ∧
      (sign b x • (U * Z b * U.conjTranspose)).mulVec (fun y => U y x) = (fun y => U y x) := by
  refine ⟨sign_isPauli b x (hU.1 _ (Z_isPauli b)), ?_⟩
  rw [Matrix.smul_mulVec, conjugate_Z_column U hu, smul_smul, sign_sq, one_smul]

/-- Orthogonality of the literal binary sign characters. -/
theorem sum_character (a : Bits n) :
    (∑ b : Bits n, sign b a) = if a = (fun _ => false) then (2 : ℂ)^n else 0 := by
  classical
  by_cases ha : a = fun _ => false
  · simp [ha, sign]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    have hai : a i = true := by cases h : a i <;> simp_all
    let e : Equiv.Perm (Bits n) :=
      ⟨xorBits (fun j => decide (j=i)), xorBits (fun j => decide (j=i)),
        fun b => xorBits_self _ b, fun b => xorBits_self _ b⟩
    have hs := Equiv.sum_comp e (fun b => sign b a)
    have he : ∀ b, sign (e b) a = -sign b a := by
      intro b
      change sign (xorBits (fun j => decide (j=i)) b) a = _
      rw [sign_xor_left, sign_single, hai]
      simp
    simp only [he, Finset.sum_neg_distrib] at hs
    simp only [ha, ite_false]
    linear_combination -hs / 2

theorem character_orthogonality (x y : Bits n) :
    (∑ b : Bits n, sign b x * sign b y) = if x = y then (2 : ℂ)^n else 0 := by
  simp_rw [← sign_xor_right]
  rw [sum_character]
  have h : xorBits x y = (fun _ => false) ↔ x = y := by
    constructor
    · intro he
      funext i
      have hi := congrFun he i
      cases hx : x i <;> cases hy : y i <;> simp_all [xorBits]
    · intro he; subst y
      funext i; cases hx : x i <;> simp [xorBits, hx]
  simp only [h]

def basisProjector (x : Bits n) : QMatrix n := fun y z => if y = x ∧ z = x then 1 else 0

/-- The computational rank-one projector is the exact character average. -/
theorem pauli_projector (x : Bits n) :
    (∑ b : Bits n, sign b x • Z b) = (2 : ℂ)^n • basisProjector x := by
  classical
  ext y z
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Z_apply, basisProjector]
  by_cases h : y = z
  · subst z
    simp only [ite_true]
    rw [character_orthogonality]
    by_cases he : x = y <;> simp [he, eq_comm]
  · have hn : ¬ (y = x ∧ z = x) := fun he => h (he.1.trans he.2.symm)
    simp [h, hn]

theorem mul_basisProjector (U : QMatrix n) (x y z : Bits n) :
    (U * basisProjector x) y z = if z = x then U y x else 0 := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · simp [basisProjector]
  · intro j hj hne; simp [basisProjector, hne]
  · simp

theorem conjugate_basisProjector (U : QMatrix n) (x y z : Bits n) :
    (U * basisProjector x * U.conjTranspose) y z = U y x * star (U z x) := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · simp [mul_basisProjector, Matrix.conjTranspose_apply]
  · intro j hj hne; simp [mul_basisProjector, hne]
  · simp

/-- A Clifford column's density matrix is the exact stabilizer sum. The identity
itself holds for all matrices; Cliffordness makes every summand a literal Pauli. -/
theorem stabilizer_projector (U : QMatrix n) (x : Bits n) :
    (∑ b : Bits n, sign b x • (U * Z b * U.conjTranspose)) =
      (2 : ℂ)^n • (U * basisProjector x * U.conjTranspose) := by
  calc
    _ = U * (∑ b : Bits n, sign b x • Z b) * U.conjTranspose := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [pauli_projector, Matrix.mul_smul, Matrix.smul_mul]

theorem stabilizer_sum_probability (U : QMatrix n) (x y : Bits n) :
    (∑ b : Bits n, (sign b x • (U * Z b * U.conjTranspose)) y y) =
      (2 : ℂ)^n * (Complex.normSq (U y x) : ℂ) := by
  have h := congrArg (fun M : QMatrix n => M y y) (stabilizer_projector U x)
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, conjugate_basisProjector,
    mul_comm, Complex.star_def, Complex.normSq_eq_conj_mul_self] using h

end AmplitudeNorm.CliffordStabilizers
