import AmplitudeNorm.CliffordFrameAlgebraic

/-! Literal Clifford normalization is preserved by every legal ordered placement.
Spectator Paulis commute with the placed matrix; local Paulis are lifted exactly. -/
noncomputable section
namespace AmplitudeNorm.CliffordPlacement
open CircuitUnitarity PauliCentralizer PauliAlgebra
variable {m n : ℕ}

def extendBits (p : Fin m ↪ Fin n) (a : Bits m) : Bits n := fillPorts p (fun _ => false) a

def outsideBits (p : Fin m ↪ Fin n) (a : Bits n) : Bits n :=
  fun i => if i ∈ Set.range p then false else a i

@[simp] theorem extend_on (p : Fin m ↪ Fin n) (a : Bits m) (j : Fin m) :
    extendBits p a (p j) = a j := fillPorts_on_port p _ a j

theorem extend_off (p : Fin m ↪ Fin n) (a : Bits m) (i : Fin n)
    (hi : i ∉ Set.range p) : extendBits p a i = false := fillPorts_off_port p _ a i hi

@[simp] theorem outside_on (p : Fin m ↪ Fin n) (a : Bits n) (j : Fin m) :
    outsideBits p a (p j) = false := by simp [outsideBits]

theorem outside_off (p : Fin m ↪ Fin n) (a : Bits n) (i : Fin n)
    (hi : i ∉ Set.range p) : outsideBits p a i = a i := by simp [outsideBits, hi]

theorem split_bits (p : Fin m ↪ Fin n) (a : Bits n) :
    xorBits (outsideBits p a) (extendBits p (a ∘ p)) = a := by
  funext i
  by_cases h : i ∈ Set.range p
  · obtain ⟨j,rfl⟩ := h
    simp [xorBits]
  · simp [xorBits, outside_off p a i h, extend_off p (a ∘ p) i h]

theorem sign_extend (p : Fin m ↪ Fin n) (b : Bits m) (x : Bits n) :
    sign (extendBits p b) x = sign b (x ∘ p) := by
  classical
  unfold sign
  calc
    _ = ∏ i ∈ Finset.univ.image p, if extendBits p b i && x i then (-1 : ℂ) else 1 := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i hi hn
      have hout : i ∉ Set.range p := by simpa using hn
      simp [extend_off p b i hout]
    _ = _ := by rw [Finset.prod_image p.injective.injOn]; simp

theorem eq_xor_extend_iff (p : Fin m ↪ Fin n) (a : Bits m) (y x : Bits n) :
    y = xorBits (extendBits p a) x ↔
      SameOutside p y x ∧ y ∘ p = xorBits a (x ∘ p) := by
  constructor
  · intro h
    subst y
    constructor
    · intro i hi
      simp [xorBits, extend_off p a i hi]
    · funext j; simp [xorBits, Bool.xor_comm]
  · rintro ⟨ho,hi⟩
    funext i
    by_cases h : i ∈ Set.range p
    · obtain ⟨j,rfl⟩ := h
      simpa [xorBits] using congrFun hi j
    · simp [xorBits, extend_off p a i h, ho i h]

theorem lift_X (p : Fin m ↪ Fin n) (a : Bits m) :
    liftMatrix p (X a) = X (extendBits p a) := by
  classical
  ext y x
  simp only [liftMatrix, X_apply, eq_xor_extend_iff]
  split_ifs <;> simp_all

theorem lift_Z (p : Fin m ↪ Fin n) (b : Bits m) :
    liftMatrix p (Z b) = Z (extendBits p b) := by
  classical
  ext y x
  simp only [liftMatrix, Z_apply, sign_extend]
  by_cases he : y = x
  · subst y; simp [SameOutside]
  · have hn : ¬ (SameOutside p y x ∧ y ∘ p = x ∘ p) := by
      rintro ⟨ho,hi⟩
      apply he
      funext i
      by_cases h : i ∈ Set.range p
      · obtain ⟨j,rfl⟩ := h; exact congrFun hi j
      · exact ho i h
    split_ifs <;> simp_all

theorem lift_smul (p : Fin m ↪ Fin n) (c : ℂ) (U : QMatrix m) :
    liftMatrix p (c • U) = c • liftMatrix p U := by
  classical
  ext y x
  simp only [liftMatrix, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem lift_pauli (p : Fin m ↪ Fin n) (a b : Bits m) (k : Fin 4) :
    liftMatrix p (pauliMatrix a b k) = pauliMatrix (extendBits p a) (extendBits p b) k := by
  rw [pauli_eq_XZ, lift_smul, lift_mul, lift_X, lift_Z, ← pauli_eq_XZ]

theorem lift_isPauli (p : Fin m ↪ Fin n) {P : QMatrix m} (hP : IsPauli P) :
    IsPauli (liftMatrix p P) := by
  obtain ⟨a,b,k,rfl⟩ := hP
  rw [lift_pauli]
  exact ⟨_,_,_,rfl⟩

theorem outside_xor_comp (p : Fin m ↪ Fin n) (a x : Bits n) :
    xorBits (outsideBits p a) x ∘ p = x ∘ p := by
  funext j
  simp [xorBits]

theorem outside_same_iff (p : Fin m ↪ Fin n) (a y x : Bits n) :
    SameOutside p (xorBits (outsideBits p a) y) x ↔
      SameOutside p y (xorBits (outsideBits p a) x) := by
  constructor <;> intro h i hi
  · have h' := congrArg (Bool.xor (outsideBits p a i)) (h i hi)
    cases ha : outsideBits p a i <;> simpa [xorBits, ha] using h'
  · have h' := congrArg (Bool.xor (outsideBits p a i)) (h i hi)
    cases ha : outsideBits p a i <;> simpa [xorBits, ha] using h'

theorem outside_X_commute (p : Fin m ↪ Fin n) (a : Bits n) (U : QMatrix m) :
    X (outsideBits p a) * liftMatrix p U = liftMatrix p U * X (outsideBits p a) := by
  classical
  ext y x
  rw [X_mul, mul_X]
  simp only [liftMatrix, outside_xor_comp, outside_same_iff]

theorem sign_outside_eq (p : Fin m ↪ Fin n) (b y x : Bits n)
    (h : SameOutside p y x) : sign (outsideBits p b) y = sign (outsideBits p b) x := by
  unfold sign
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hin : i ∈ Set.range p
  · obtain ⟨j,rfl⟩ := hin; simp
  · rw [h i hin]

theorem outside_Z_commute (p : Fin m ↪ Fin n) (b : Bits n) (U : QMatrix m) :
    Z (outsideBits p b) * liftMatrix p U = liftMatrix p U * Z (outsideBits p b) := by
  classical
  ext y x
  rw [Z_mul, mul_Z]
  by_cases h : SameOutside p y x
  · simp only [liftMatrix, ite_eq_left h, sign_outside_eq p b y x h]
    ring
  · simp [liftMatrix, h]

theorem sign_outside_extend (p : Fin m ↪ Fin n) (a : Bits m) (b : Bits n) :
    sign (outsideBits p b) (extendBits p a) = 1 := by
  unfold sign
  apply Finset.prod_eq_one
  intro i hi
  by_cases hin : i ∈ Set.range p
  · obtain ⟨j,rfl⟩ := hin; simp
  · simp [extend_off p a i hin]

/-- Exact factorization into spectator and local Paulis with no discarded phase. -/
theorem pauli_split (p : Fin m ↪ Fin n) (a b : Bits n) (k : Fin 4) :
    pauliMatrix a b k =
      (X (outsideBits p a) * Z (outsideBits p b)) *
        liftMatrix p (pauliMatrix (a ∘ p) (b ∘ p) k) := by
  rw [pauli_eq_XZ, pauli_eq_XZ, lift_smul, lift_mul, lift_X, lift_Z, Matrix.mul_smul, XZ_mul,
    sign_outside_extend, one_smul, split_bits, split_bits]

/-- The normalizer condition survives a literal ordered-wire placement. -/
theorem lift_isClifford (p : Fin m ↪ Fin n) (U : QMatrix m)
    (hU : IsClifford U) :
    IsClifford (liftMatrix p U) := by
  have hf (V : QMatrix m)
      (hV : ∀ Q, IsPauli Q → IsPauli (V * Q * V.conjTranspose)) :
      ∀ P, IsPauli P → IsPauli (liftMatrix p V * P * (liftMatrix p V).conjTranspose) := by
    intro P hP
    obtain ⟨a,b,k,rfl⟩ := hP
    let S := X (outsideBits p a) * Z (outsideBits p b)
    let Q := pauliMatrix (a ∘ p) (b ∘ p) k
    have hs : IsPauli S := mul_isPauli (X_isPauli _) (Z_isPauli _)
    have hq : IsPauli Q := ⟨_,_,_,rfl⟩
    have hc : liftMatrix p V * S = S * liftMatrix p V := by
      dsimp [S]
      rw [← Matrix.mul_assoc, ← outside_X_commute, Matrix.mul_assoc,
        ← outside_Z_commute, ← Matrix.mul_assoc]
    have he : liftMatrix p V * pauliMatrix a b k * (liftMatrix p V).conjTranspose =
        S * liftMatrix p (V * Q * V.conjTranspose) := by
      rw [pauli_split p, ← lift_star, lift_mul, lift_mul]
      change liftMatrix p V * (S * liftMatrix p Q) * liftMatrix p V.conjTranspose = _
      rw [← Matrix.mul_assoc (liftMatrix p V) S, hc]
      simp only [Matrix.mul_assoc]
    rw [he]
    exact mul_isPauli hs (lift_isPauli p (hV Q hq))
  constructor
  · exact hf U hU.1
  · intro P hP
    have h := hf U.conjTranspose (fun Q hQ => by simpa using hU.2 Q hQ) P hP
    simpa only [Matrix.conjTranspose_conjTranspose, lift_star] using h

/-- Every coordinate circuit over an original common-frame library is Clifford. -/
theorem frameEval_isClifford (G : Library) (D : DiagonalUnaryFrame)
    (hD : ∀ g, IsClifford (D.conjugate (G.matrix g))) {n : ℕ} (C : Circuit G n) :
    IsClifford (C.frameEval D) := by
  induction C with
  | nil => exact isClifford_one _
  | cons p ps ih =>
    apply ih.mul
    exact lift_isClifford p.wires _ (hD _)

end AmplitudeNorm.CliffordPlacement
