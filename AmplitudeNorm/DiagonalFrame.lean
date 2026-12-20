import AmplitudeNorm.CircuitUnitarity

/-!
# Exact diagonal-frame and Clifford-normalizer identities

Frame changes are mathematical coordinates only. This file does not add any
physical gate constructor or assert a stabilizer simulation algorithm.
-/
namespace AmplitudeNorm

@[simp] theorem DiagonalUnaryFrame.norm_tensorEntry (D : DiagonalUnaryFrame)
    {n : ℕ} (x : Bits n) : ‖D.tensorEntry x‖ = 1 := by
  simp [DiagonalUnaryFrame.tensorEntry, norm_prod, D.unit_modulus]

@[simp] theorem DiagonalUnaryFrame.tensorEntry_ne_zero (D : DiagonalUnaryFrame)
    {n : ℕ} (x : Bits n) : D.tensorEntry x ≠ 0 := by
  exact norm_ne_zero_iff.mp (by rw [D.norm_tensorEntry]; norm_num)

@[simp] theorem DiagonalUnaryFrame.star_mul_tensorEntry (D : DiagonalUnaryFrame)
    {n : ℕ} (x : Bits n) : star (D.tensorEntry x) * D.tensorEntry x = 1 := by
  rw [Complex.star_def, Complex.conj_mul', D.norm_tensorEntry]
  norm_num

@[simp] theorem DiagonalUnaryFrame.tensorEntry_mul_star (D : DiagonalUnaryFrame)
    {n : ℕ} (x : Bits n) : D.tensorEntry x * star (D.tensorEntry x) = 1 := by
  rw [mul_comm, D.star_mul_tensorEntry]

/-- A coordinate matrix, not a physical library gate. -/
noncomputable def DiagonalUnaryFrame.tensorMatrix (D : DiagonalUnaryFrame) (n : ℕ) : QMatrix n :=
  Matrix.diagonal D.tensorEntry

theorem DiagonalUnaryFrame.conjugate_eq (D : DiagonalUnaryFrame) {n : ℕ} (U : QMatrix n) :
    D.conjugate U = (D.tensorMatrix n).conjTranspose * U * D.tensorMatrix n := by
  classical
  ext y x
  simp [DiagonalUnaryFrame.conjugate, DiagonalUnaryFrame.tensorMatrix]

@[simp] theorem DiagonalUnaryFrame.tensorMatrix_left_unitary (D : DiagonalUnaryFrame) (n : ℕ) :
    (D.tensorMatrix n).conjTranspose * D.tensorMatrix n = 1 := by
  classical
  ext y x
  by_cases h : y = x
  · subst x
    simp [DiagonalUnaryFrame.tensorMatrix, Complex.conj_mul']
  · simp [DiagonalUnaryFrame.tensorMatrix, h]

@[simp] theorem DiagonalUnaryFrame.tensorMatrix_right_unitary (D : DiagonalUnaryFrame) (n : ℕ) :
    D.tensorMatrix n * (D.tensorMatrix n).conjTranspose = 1 := by
  classical
  ext y x
  by_cases h : y = x
  · subst x
    simp [DiagonalUnaryFrame.tensorMatrix, Complex.mul_conj']
  · simp [DiagonalUnaryFrame.tensorMatrix, h]

@[simp] theorem DiagonalUnaryFrame.conjugate_one (D : DiagonalUnaryFrame) (n : ℕ) :
    D.conjugate (1 : QMatrix n) = 1 := by
  rw [D.conjugate_eq, Matrix.mul_one, D.tensorMatrix_left_unitary]

theorem DiagonalUnaryFrame.conjugate_mul (D : DiagonalUnaryFrame) {n : ℕ} (A B : QMatrix n) :
    D.conjugate (A * B) = D.conjugate A * D.conjugate B := by
  simp only [D.conjugate_eq]
  calc
    _ = (D.tensorMatrix n).conjTranspose * A *
        (D.tensorMatrix n * (D.tensorMatrix n).conjTranspose) * B * D.tensorMatrix n := by
      rw [D.tensorMatrix_right_unitary, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The endpoint frame only changes phases, never the amplitude modulus. -/
theorem DiagonalUnaryFrame.norm_conjugate_entry (D : DiagonalUnaryFrame)
    {n : ℕ} (U : QMatrix n) (y x : Bits n) : ‖D.conjugate U y x‖ = ‖U y x‖ := by
  simp [DiagonalUnaryFrame.conjugate]

theorem DiagonalUnaryFrame.entry_of_conjugate (D : DiagonalUnaryFrame)
    {n : ℕ} (U : QMatrix n) (y x : Bits n) :
    U y x = D.tensorEntry y * D.conjugate U y x * star (D.tensorEntry x) := by
  unfold DiagonalUnaryFrame.conjugate
  calc
    U y x = (D.tensorEntry y * star (D.tensorEntry y)) * U y x *
        (D.tensorEntry x * star (D.tensorEntry x)) := by rw [D.tensorEntry_mul_star, D.tensorEntry_mul_star]; simp
    _ = _ := by ring

/-- Equal spectator bits cancel exactly from the diagonal-frame phase. -/
theorem DiagonalUnaryFrame.phase_selected (D : DiagonalUnaryFrame) {m n : ℕ}
    (ports : Fin m ↪ Fin n) (y x : Bits n)
    (h : CircuitUnitarity.SameOutside ports y x) :
    star (D.tensorEntry y) * D.tensorEntry x =
      star (D.tensorEntry (y ∘ ports)) * D.tensorEntry (x ∘ ports) := by
  classical
  simp only [DiagonalUnaryFrame.tensorEntry, star_prod, ← Finset.prod_mul_distrib]
  have hone (i : Fin n) (hi : i ∉ Finset.univ.image ports) :
      star (D.entry (y i)) * D.entry (x i) = 1 := by
    have hout : i ∉ Set.range ports := by simpa using hi
    rw [h i hout, Complex.star_def, Complex.conj_mul', D.unit_modulus]
    norm_num
  calc
    _ = ∏ i ∈ Finset.univ.image ports, star (D.entry (y i)) * D.entry (x i) := by
      symm
      exact Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => hone i hi)
    _ = _ := by rw [Finset.prod_image ports.injective.injOn]; rfl

/-- Mathematical frame changes commute with every legal ordered placement. -/
theorem DiagonalUnaryFrame.conjugate_lift (D : DiagonalUnaryFrame) {m n : ℕ}
    (ports : Fin m ↪ Fin n) (U : QMatrix m) :
    D.conjugate (CircuitUnitarity.liftMatrix ports U) =
      CircuitUnitarity.liftMatrix ports (D.conjugate U) := by
  classical
  ext y x
  by_cases h : CircuitUnitarity.SameOutside ports y x
  · simp only [DiagonalUnaryFrame.conjugate, CircuitUnitarity.liftMatrix, ite_eq_left h]
    calc
      _ = (star (D.tensorEntry y) * D.tensorEntry x) * U (y ∘ ports) (x ∘ ports) := by ring
      _ = _ := by rw [D.phase_selected ports y x h]; ring
  · simp [DiagonalUnaryFrame.conjugate, CircuitUnitarity.liftMatrix, h]

/-- The coordinate evaluation uses the same gate list and placements; it does
not assert that the conjugated matrices are physical library gates. -/
noncomputable def Circuit.frameEval {G : Library} {n : ℕ} (D : DiagonalUnaryFrame) :
    Circuit G n → QMatrix n
  | [] => 1
  | p :: ps => Circuit.frameEval D ps *
      CircuitUnitarity.liftMatrix p.wires (D.conjugate (G.matrix p.gate))

theorem Circuit.frameEval_eq {G : Library} {n : ℕ} (D : DiagonalUnaryFrame)
    (C : Circuit G n) : C.frameEval D = D.conjugate C.eval := by
  induction C with
  | nil => exact (D.conjugate_one n).symm
  | cons p ps ih =>
    rw [Circuit.frameEval, Circuit.eval_cons, D.conjugate_mul, ih,
      CircuitUnitarity.placed_eq_lift, D.conjugate_lift]

theorem Circuit.amplitude_from_frame {G : Library} {n : ℕ} (D : DiagonalUnaryFrame)
    (C : Circuit G n) (x y : Bits n) :
    C.amplitude x y = D.tensorEntry y * C.frameEval D y x * star (D.tensorEntry x) := by
  rw [Circuit.frameEval_eq]
  exact D.entry_of_conjugate C.eval y x

theorem isClifford_one (n : ℕ) : IsClifford (1 : QMatrix n) := by
  constructor <;> intro P hP <;> simpa using hP

theorem IsClifford.mul {n : ℕ} {A B : QMatrix n} (hA : IsClifford A) (hB : IsClifford B) :
    IsClifford (A * B) := by
  constructor
  · intro P hP
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hA.1 _ (hB.1 _ hP)
  · intro P hP
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hB.2 _ (hA.2 _ hP)

theorem IsClifford.conjTranspose {n : ℕ} {U : QMatrix n} (hU : IsClifford U) :
    IsClifford U.conjTranspose := by
  simpa [IsClifford, and_comm] using hU

/-- Global phases are already quotiented by the literal normalizer predicate. -/
theorem isClifford_phase_iff {n : ℕ} (U : QMatrix n) (c : ℂ) (hc : ‖c‖ = 1) :
    IsClifford (c • U) ↔ IsClifford U := by
  have hs : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc]
    norm_num
  have hs' : c * star c = 1 := by simpa [mul_comm] using hs
  simp only [IsClifford, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hs, hs', one_smul]

end AmplitudeNorm
