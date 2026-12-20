import AmplitudeNorm.CoherentControlTransitions
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The directed transition family cannot occupy a nonzero diagonal tracefree
line. The argument uses only operator identities and unitary block transport;
no Pauli addition or mathematical basis change is declared physical. -/
noncomputable section
namespace AmplitudeNorm.CoherentControl
open scoped Kronecker
variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev BipartiteMatrix (α : Type*) := Matrix (Bool × α) (Bool × α) ℂ

def localMatrixUnit (a b : Bool) : BipartiteMatrix α :=
  Matrix.kronecker (Matrix.single a b (1 : ℂ)) (1 : Matrix α α ℂ)

def transportedUnit (U : BipartiteMatrix α) (a b : Bool) : BipartiteMatrix α :=
  U.conjTranspose * localMatrixUnit a b * U

@[simp] theorem localMatrixUnit_adjoint (a b : Bool) :
    (localMatrixUnit (α := α) a b).conjTranspose = localMatrixUnit b a := by
  simp [localMatrixUnit, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single]

theorem localMatrixUnit_mul (a b c : Bool) :
    localMatrixUnit (α := α) a b * localMatrixUnit b c = localMatrixUnit a c := by
  have h := Matrix.mul_kronecker_mul (Matrix.single a b (1 : ℂ)) (Matrix.single b c 1)
    (1 : Matrix α α ℂ) (1 : Matrix α α ℂ)
  simpa [localMatrixUnit] using h.symm

@[simp] theorem transportedUnit_adjoint (U : BipartiteMatrix α) (a b : Bool) :
    (transportedUnit U a b).conjTranspose = transportedUnit U b a := by
  simp [transportedUnit, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Literal block-duality coefficients of a transported unary matrix unit. -/
theorem transportedUnit_apply (U : BipartiteMatrix α) (a b r c : Bool) (s t : α) :
    transportedUnit U a b (r, s) (c, t) =
      ∑ z : α, star (U (a, z) (r, s)) * U (b, z) (c, t) := by
  classical
  cases a <;> cases b <;> simp [transportedUnit, localMatrixUnit, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.single, Matrix.one_apply, Finset.sum_mul,
    mul_ite, ite_mul]

/-- Transport preserves the matrix-unit multiplication table by unitarity. -/
theorem transportedUnit_mul (U : BipartiteMatrix α) (hU : U * U.conjTranspose = 1)
    (a b c : Bool) : transportedUnit U a b * transportedUnit U b c = transportedUnit U a c := by
  unfold transportedUnit
  calc
    _ = U.conjTranspose * (localMatrixUnit a b * (U * U.conjTranspose) * localMatrixUnit b c) * U := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, localMatrixUnit_mul]

/-- Block diagonality on one input qubit, independent of any Pauli coordinates. -/
def InputBlockDiagonal (M : BipartiteMatrix α) : Prop :=
  (∀ s t, M (false, s) (true, t) = 0) ∧ (∀ s t, M (true, s) (false, t) = 0)

theorem inputBlockDiagonal_mul (A B : BipartiteMatrix α)
    (hA : InputBlockDiagonal A) (hB : InputBlockDiagonal B) : InputBlockDiagonal (A * B) := by
  constructor
  · intro s t
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [hA.1, hB.1]
  · intro s t
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [hA.2, hB.2]

/-- The actual linear ancillary transition family in operator coordinates. -/
def transitionFamily (U : BipartiteMatrix α) (B : Matrix α α ℂ) : Matrix Bool Bool ℂ :=
  fun a b => ∑ s, ∑ t, B s t * transportedUnit U b a (true, t) (false, s)

/-- A single ancillary matrix unit tests an individual transported input block. -/
theorem transitionFamily_single (U : BipartiteMatrix α) (s t : α) (a b : Bool) :
    transitionFamily U (Matrix.single s t 1) a b = transportedUnit U b a (true, t) (false, s) := by
  simp [transitionFamily, Matrix.single, ite_mul, ite_and]

/-- Vanishing offdiagonal output coefficients makes both transported matrix
units block diagonal on the input qubit, using their adjoint relation. -/
theorem transported_offdiagonal_blockDiagonal (U : BipartiteMatrix α)
    (h01 : ∀ B : Matrix α α ℂ, transitionFamily U B false true = 0)
    (h10 : ∀ B : Matrix α α ℂ, transitionFamily U B true false = 0) :
    InputBlockDiagonal (transportedUnit U false true) ∧
    InputBlockDiagonal (transportedUnit U true false) := by
  have hA s t : transportedUnit U false true (true, t) (false, s) = 0 := by
    simpa only [transitionFamily_single] using h10 (Matrix.single s t 1)
  have hB s t : transportedUnit U true false (true, t) (false, s) = 0 := by
    simpa only [transitionFamily_single] using h01 (Matrix.single s t 1)
  have hAr s t : transportedUnit U false true (false, s) (true, t) = 0 := by
    have h := congrArg star (hB s t)
    have he := congrArg (fun M : BipartiteMatrix α => M (false, s) (true, t))
      (transportedUnit_adjoint U true false)
    simpa only [Matrix.conjTranspose_apply, star_zero] using he.symm.trans h
  have hBr s t : transportedUnit U true false (false, s) (true, t) = 0 := by
    have h := congrArg star (hA s t)
    have he := congrArg (fun M : BipartiteMatrix α => M (false, s) (true, t))
      (transportedUnit_adjoint U false true)
    simpa only [Matrix.conjTranspose_apply, star_zero] using he.symm.trans h
  exact ⟨⟨hAr, fun s t => hA t s⟩, ⟨hBr, fun s t => hB t s⟩⟩

/-- A unitary transition family contained in the diagonal line is zero.
This is stronger than the tracefree Pauli-Z-line case and uses only the
vanishing offdiagonal coefficients. -/
theorem transitionFamily_diagonal_implies_zero (U : BipartiteMatrix α)
    (hU : U * U.conjTranspose = 1)
    (h01 : ∀ B : Matrix α α ℂ, transitionFamily U B false true = 0)
    (h10 : ∀ B : Matrix α α ℂ, transitionFamily U B true false = 0) :
    ∀ B : Matrix α α ℂ, transitionFamily U B = 0 := by
  obtain ⟨hA, hB⟩ := transported_offdiagonal_blockDiagonal U h01 h10
  have h00 : InputBlockDiagonal (transportedUnit U false false) := by
    rw [← transportedUnit_mul U hU false true false]
    exact inputBlockDiagonal_mul _ _ hA hB
  have h11 : InputBlockDiagonal (transportedUnit U true true) := by
    rw [← transportedUnit_mul U hU true false true]
    exact inputBlockDiagonal_mul _ _ hB hA
  intro B
  ext a b
  cases a <;> cases b
  · simp [transitionFamily, h00.2]
  · exact h01 B
  · exact h10 B
  · simp [transitionFamily, h11.2]

/-- The family is linear in the ancillary operator. This extends polynomially
proved identities, without turning an operator sum into a physical gadget. -/
def transitionFamilyLinear (U : BipartiteMatrix α) : Matrix α α ℂ →ₗ[ℂ] Matrix Bool Bool ℂ where
  toFun := transitionFamily U
  map_add' A B := by
    ext a b
    simp [transitionFamily, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    ext a b
    simp only [transitionFamily, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    apply Finset.sum_congr rfl
    intro t ht
    ring

/-- A unitary output vector with one computational input and arbitrary
ancillary input coefficients. -/
def branchVector (U : BipartiteMatrix α) (b : Bool) (s : α → ℂ) : Bool × α → ℂ :=
  fun y => ∑ x, U y (b, x) * s x

/-- Reduced directed transitions on rank-one ancillary operators match the
actual state/effect coefficient formula exactly. -/
theorem transitionFamily_rankOne (U : BipartiteMatrix α) (s t : α → ℂ) (a b : Bool) :
    transitionFamily U (fun i j => s i * star (t j)) a b =
      ∑ z, branchVector U false s (a, z) * star (branchVector U true t (b, z)) := by
  simp only [transitionFamily, transportedUnit_apply, branchVector, star_sum, star_mul,
    Finset.mul_sum, Finset.sum_mul]
  have swapSums (f : α → α → α → ℂ) :
      (∑ i, ∑ j, ∑ z, f i j z) = ∑ z, ∑ j, ∑ i, f i j z := by
    calc
      _ = ∑ i, ∑ z, ∑ j, f i j z := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
      _ = ∑ z, ∑ i, ∑ j, f i j z := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [Finset.sum_comm]
  rw [swapSums]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Rewriting the output coefficients in the actual last-retained-wire order. -/
def bipartiteState {n : ℕ} (v : Bool × Bits n → ℂ) : Matrix (Bits (n+1)) (Bits 0) ℂ :=
  fun x _ => v (x (CircuitTensor.right n 1 0), x ∘ CircuitTensor.left n 1)

theorem transitionMatrix_bipartite {n : ℕ} (v w : Bool × Bits n → ℂ) (a b : Bool) :
    transitionMatrix (bipartiteState v) (bipartiteState w) (fun _ => a) (fun _ => b) =
      ∑ z, v (a, z) * star (w (b, z)) := by
  unfold transitionMatrix bipartiteState
  apply Finset.sum_congr rfl
  intro z hz
  have ha : CircuitTensor.join z (fun _ : Fin 1 => a) ∘ CircuitTensor.left n 1 = z := by
    funext i
    simp [CircuitTensor.join, CircuitTensor.left]
  have hb : CircuitTensor.join z (fun _ : Fin 1 => b) ∘ CircuitTensor.left n 1 = z := by
    funext i
    simp [CircuitTensor.join, CircuitTensor.left]
  rw [ha, hb]
  simp [CircuitTensor.join, CircuitTensor.right]

/-- Exact bridge from the operator transition family to the earlier acyclic
physical transition semantics, with no omitted scalar or reorientation. -/
theorem transitionFamily_physical_coefficients {n : ℕ}
    (U : BipartiteMatrix (Bits n)) (s t : Bits n → ℂ) (a b : Bool) :
    transitionFamily U (fun i j => s i * star (t j)) a b =
      transitionMatrix (bipartiteState (branchVector U false s))
        (bipartiteState (branchVector U true t)) (fun _ => a) (fun _ => b) := by
  rw [transitionMatrix_bipartite]
  exact transitionFamily_rankOne U s t a b

end AmplitudeNorm.CoherentControl
