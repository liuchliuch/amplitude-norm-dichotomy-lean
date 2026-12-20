import AmplitudeNorm.CliffordPlacement

/-! Restricting a literal placed Pauli removes idle wires without any new phase
or normalizer assumption. This includes cancellation of a spectator Pauli. -/
noncomputable section
namespace AmplitudeNorm.PauliPlacementRestriction
open CircuitUnitarity CliffordPlacement PauliCentralizer PauliAlgebra
variable {m n : ℕ}

theorem lift_entry (p : Fin m ↪ Fin n) (M : QMatrix m) (y x : Bits m) :
    liftMatrix p M (extendBits p y) (extendBits p x) = M y x := by
  have ho : SameOutside p (extendBits p y) (extendBits p x) := by
    intro i hi
    rw [extend_off p y i hi, extend_off p x i hi]
  unfold liftMatrix
  rw [if_pos ho]
  change M (fillPorts p (fun _ => false) y ∘ p) (fillPorts p (fun _ => false) x ∘ p) = M y x
  rw [fill_comp, fill_comp]

theorem isPauli_of_lift (p : Fin m ↪ Fin n) (M : QMatrix m)
    (hM : IsPauli (liftMatrix p M)) : IsPauli M := by
  classical
  obtain ⟨a,b,k,hM⟩ := hM
  let z : Bits n := fun _ => false
  have hp : pauliMatrix a b k a z = Complex.I ^ k.val := by simp [pauliMatrix,z]
  have ho : SameOutside p a z := by
    by_contra hn
    have he := congrArg (fun N : QMatrix n => N a z) hM
    rw [liftMatrix, if_neg hn, hp] at he
    exact (pow_ne_zero k.val Complex.I_ne_zero) he.symm
  have hzero : outsideBits p a = (fun _ => false) := by
    funext i
    by_cases hi : i ∈ Set.range p
    · simp [outsideBits,hi]
    · rw [outside_off p a i hi]
      exact ho i hi
  have heq : liftMatrix p M = Z (outsideBits p b) *
      liftMatrix p (pauliMatrix (a ∘ p) (b ∘ p) k) := by
    rw [hM, pauli_split, hzero, X_zero, Matrix.one_mul]
  refine ⟨a ∘ p,b ∘ p,k,?_⟩
  ext y x
  have he := congrArg (fun N : QMatrix n => N (extendBits p y) (extendBits p x)) heq
  rw [lift_entry, Z_mul, sign_outside_extend, one_mul, lift_entry] at he
  exact he

theorem lift_isPauli_iff (p : Fin m ↪ Fin n) (M : QMatrix m) :
    IsPauli (liftMatrix p M) ↔ IsPauli M :=
  ⟨isPauli_of_lift p M, lift_isPauli p⟩

theorem isPauli_of_lift_mul (p : Fin m ↪ Fin n) (M : QMatrix m) (Q : QMatrix n)
    (hQ : IsPauli Q) (h : IsPauli (liftMatrix p M * Q)) : IsPauli M := by
  apply isPauli_of_lift p
  have hh := mul_isPauli h (conjTranspose_isPauli hQ)
  rwa [Matrix.mul_assoc, right_unitary hQ, Matrix.mul_one] at hh

end AmplitudeNorm.PauliPlacementRestriction
