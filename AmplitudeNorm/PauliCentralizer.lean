import AmplitudeNorm.PhysicalModel

/-! # The literal Pauli representation has scalar commutant
These are matrix identities for the physical bit basis, not an assumed
irreducibility axiom or a stabilizer simulation algorithm. -/
namespace AmplitudeNorm.PauliCentralizer

variable {n : ℕ}

def xorBits (a x : Bits n) : Bits n := fun i => Bool.xor (a i) (x i)

@[simp] theorem xorBits_self (a x : Bits n) : xorBits a (xorBits a x) = x := by
  funext i
  cases ha : a i <;> cases hx : x i <;> simp [xorBits, ha, hx]

@[simp] theorem xorBits_zero (a : Bits n) : xorBits a (fun _ => false) = a := by
  funext i
  cases h : a i <;> simp [xorBits, h]

noncomputable def sign (b x : Bits n) : ℂ := ∏ i, if b i && x i then (-1 : ℂ) else 1

noncomputable def X (a : Bits n) : QMatrix n := pauliMatrix a (fun _ => false) 0
noncomputable def Z (b : Bits n) : QMatrix n := pauliMatrix (fun _ => false) b 0

@[simp] theorem X_apply (a : Bits n) (y x : Bits n) :
    X a y x = if y = xorBits a x then 1 else 0 := by
  simp only [X, pauliMatrix, Fin.val_zero, pow_zero, Bool.false_and,
    Bool.false_eq_true, ite_false, Finset.prod_const_one, one_mul]
  rfl

@[simp] theorem Z_apply (b : Bits n) (y x : Bits n) :
    Z b y x = if y = x then sign b x else 0 := by
  simp [Z, pauliMatrix, sign]

 theorem X_isPauli (a : Bits n) : IsPauli (X a) := ⟨a, (fun _ => false), 0, rfl⟩
 theorem Z_isPauli (b : Bits n) : IsPauli (Z b) := ⟨(fun _ => false), b, 0, rfl⟩

 theorem X_mul (a : Bits n) (M : QMatrix n) (y x : Bits n) :
    (X a * M) y x = M (xorBits a y) x := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (xorBits a y)]
  · simp
  · intro b _ hb
    have h : y ≠ xorBits a b := by
      intro he
      have := congrArg (xorBits a) he
      simp only [xorBits_self] at this
      exact hb this.symm
    simp [h]
  · simp

 theorem mul_X (a : Bits n) (M : QMatrix n) (y x : Bits n) :
    (M * X a) y x = M y (xorBits a x) := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (xorBits a x)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

 theorem Z_mul (b : Bits n) (M : QMatrix n) (y x : Bits n) :
    (Z b * M) y x = sign b y * M y x := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

 theorem mul_Z (b : Bits n) (M : QMatrix n) (y x : Bits n) :
    (M * Z b) y x = M y x * sign b x := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · simp
  · intro i _ hi; simp [hi]
  · simp

 theorem sign_single (i : Fin n) (x : Bits n) :
    sign (fun j => decide (j = i)) x = if x i then -1 else 1 := by
  classical
  unfold sign
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

 theorem off_diagonal_zero (M : QMatrix n)
    (h : ∀ b : Bits n, Z b * M = M * Z b) (y x : Bits n) (hne : y ≠ x) :
    M y x = 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have he := congrArg (fun A : QMatrix n => A y x) (h (fun j => decide (j = i)))
  rw [Z_mul, mul_Z, sign_single, sign_single] at he
  cases hy : y i <;> cases hx : x i
  · exact False.elim (hi (hy.trans hx.symm))
  · norm_num [hy, hx] at he
    linear_combination he / 2
  · norm_num [hy, hx] at he
    linear_combination -he / 2
  · exact False.elim (hi (hy.trans hx.symm))

/-- Commutation with the literal Pauli family determines a scalar matrix. -/
theorem scalar_of_commutes (M : QMatrix n)
    (h : ∀ P, IsPauli P → P * M = M * P) : ∃ c : ℂ, M = c • 1 := by
  classical
  let zero : Bits n := fun _ => false
  refine ⟨M zero zero, ?_⟩
  ext y x
  by_cases hyx : y = x
  · subst x
    have he := congrArg (fun A : QMatrix n => A zero y) (h (X y) (X_isPauli y))
    rw [X_mul, mul_X] at he
    have hyy : xorBits y y = zero := by
      funext i
      cases hy : y i <;> simp [xorBits, zero, hy]
    simpa [zero, hyy] using he
  · have hz := off_diagonal_zero M (fun b => h (Z b) (Z_isPauli b)) y x hyx
    simp [hz, hyx]

/-- Equal conjugation actions determine unitary matrices up to a unit phase. -/
theorem phase_of_same_action (U V : QMatrix n)
    (hUl : U.conjTranspose * U = 1) (hUr : U * U.conjTranspose = 1)
    (hVl : V.conjTranspose * V = 1)
    (h : ∀ P, IsPauli P → U * P * U.conjTranspose = V * P * V.conjTranspose) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ V = c • U := by
  classical
  have hcomm : ∀ P, IsPauli P → P * (U.conjTranspose * V) = (U.conjTranspose * V) * P := by
    intro P hP
    have he := congrArg (fun A => U.conjTranspose * A * V) (h P hP)
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc U.conjTranspose U, hUl,
      Matrix.one_mul, hVl, Matrix.mul_one] using he
  obtain ⟨c, hc⟩ := scalar_of_commutes (U.conjTranspose * V) hcomm
  have hv : V = c • U := by
    calc
      V = U * (U.conjTranspose * V) := by rw [← Matrix.mul_assoc, hUr, Matrix.one_mul]
      _ = c • U := by rw [hc, Matrix.mul_smul, Matrix.mul_one]
  have he : (star c * c) • (1 : QMatrix n) = 1 := by
    simpa only [hv, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hUl, mul_comm c (star c)] using hVl
  have hs : star c * c = 1 := by
    simpa using congrArg (fun A : QMatrix n => A (fun _ => false) (fun _ => false)) he
  have hn := congrArg norm hs
  simp only [norm_mul, norm_star, norm_one] at hn
  refine ⟨c, ?_, hv⟩
  nlinarith [norm_nonneg c]

/-- The concrete Pauli set is finite, with exactly the permitted four phases. -/
theorem finite_pauli (n : ℕ) : Set.Finite {P : QMatrix n | IsPauli P} := by
  have hr := Set.finite_range (fun t : Bits n × Bits n × Fin 4 => pauliMatrix t.1 t.2.1 t.2.2)
  apply hr.subset
  rintro P ⟨a,b,k,rfl⟩
  exact ⟨(a,b,k), rfl⟩

/-- There are finitely many unitary Clifford matrices modulo global phase.
This is an existence theorem; it does not assume stabilizer enumeration. -/
theorem finite_clifford_representatives (n : ℕ) :
    ∃ s : Finset (QMatrix n), ∀ U : QMatrix n,
      U.conjTranspose * U = 1 → U * U.conjTranspose = 1 → IsClifford U →
      ∃ V ∈ s, ∃ c : ℂ, ‖c‖ = 1 ∧ U = c • V := by
  classical
  let Pauli := {P : QMatrix n // IsPauli P}
  let : Fintype Pauli := (finite_pauli n).fintype
  let Realizes (f : Pauli → Pauli) (U : QMatrix n) : Prop :=
    U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 ∧ IsClifford U ∧
      ∀ P : Pauli, U * P.val * U.conjTranspose = (f P).val
  let chooseMatrix (f : Pauli → Pauli) : QMatrix n :=
    if h : ∃ U, Realizes f U then Classical.choose h else 1
  refine ⟨Finset.univ.image chooseMatrix, ?_⟩
  intro U hUl hUr hU
  let f : Pauli → Pauli := fun P => ⟨U * P.val * U.conjTranspose, hU.1 P.val P.property⟩
  have hex : ∃ W, Realizes f W := ⟨U, hUl, hUr, hU, fun _ => rfl⟩
  have hv : Realizes f (chooseMatrix f) := by
    dsimp only [chooseMatrix]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  refine ⟨chooseMatrix f, Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩, ?_⟩
  apply phase_of_same_action (chooseMatrix f) U hv.1 hv.2.1 hUl
  intro P hP
  exact hv.2.2.2 ⟨P,hP⟩

end AmplitudeNorm.PauliCentralizer
