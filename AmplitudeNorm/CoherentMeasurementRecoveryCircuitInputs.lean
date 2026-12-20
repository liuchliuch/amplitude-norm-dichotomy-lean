import AmplitudeNorm.CoherentMeasurementRecoveryGenericInversion
import AmplitudeNorm.CompactBoundaryProducts
import AmplitudeNorm.CompactUnaryMarginal

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open CoherentControl CircuitTensor CompactUnary
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Full open-register realization of an actual ordered unitary circuit. -/
def openCircuit {G : Library} {n : ℕ} (C : Circuit G n) : Gadget G n n where
  width := n
  circuit := C
  inputPorts := Function.Embedding.refl _
  outputPorts := Function.Embedding.refl _
  initialBits := fun _ => false
  finalBits := fun _ => false

@[simp] theorem openCircuit_matrix {G : Library} {n : ℕ} (C : Circuit G n) :
    (openCircuit C).matrix = C.eval := by
  funext y x
  simp [openCircuit, Gadget.matrix, GadgetNetwork.fill_identity, Circuit.amplitude]

theorem circuit_available {G : Library} {n : ℕ} (C : Circuit G n) :
    C.eval ∈ rectangularClosure G n n := by
  simpa using rectangular_actual_mem (openCircuit C)

/-- A prepared n-qubit state next to the retained last input wire. -/
def inputFromVector {R : Type*} [CommRing R] {n : ℕ} (v : Bits n → R) :
    Matrix (Bits (n+1)) (Bits 1) R :=
  fun y x => v (y ∘ left n 1) * (1 : Matrix (Bits 1) (Bits 1) R) (y ∘ right n 1) x

/-- Arbitrary closure-valued product preparations remain physically available. -/
def boundaryProductState {n : ℕ} (v : Fin n → UnaryState) : Matrix (Bits n) (Bits 0) ℂ :=
  fun x _ => ∏ i, v i (fun _ => x i) Fin.elim0

theorem boundaryProductState_available {G : Library} {n : ℕ}
    (v : Fin n → UnaryState) (hv : ∀ i, v i ∈ rectangularClosure G 0 1) :
    boundaryProductState v ∈ rectangularClosure G 0 n := by
  have hpi : v ∈ closure (Set.pi Set.univ (fun _ : Fin n => rectangularActual G 0 1)) := by
    rw [closure_pi_set]
    exact fun i _ => hv i
  have him := image_closure_subset_closure_image
    (show Continuous (boundaryProductState (n := n)) by unfold boundaryProductState; fun_prop)
    (Set.mem_image_of_mem _ hpi)
  apply closure_mono ?_ him
  rintro _ ⟨w, hw, rfl⟩
  choose T c hc he using fun i => hw i (Set.mem_univ i)
  refine ⟨CompactBoundary.productState n T, ∏ i, c i,
    Finset.prod_ne_zero_iff.mpr (fun i _ => hc i), ?_⟩
  funext x z
  simp only [Matrix.smul_apply, smul_eq_mul, CompactBoundary.productState_matrix,
    boundaryProductState, ← he, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- Adjoining an untouched unary wire is a literal tensor gadget, extended by
continuity to closure-valued preparations. -/
theorem inputFromVector_available {G : Library} {n : ℕ} (v : Bits n → ℂ)
    (hv : (fun x (_ : Bits 0) => v x) ∈ rectangularClosure G 0 n) :
    inputFromVector v ∈ rectangularClosure G 1 (n+1) := by
  let f : Matrix (Bits n) (Bits 0) ℂ → Matrix (Bits (n+1)) (Bits 1) ℂ :=
    fun S => inputFromVector (fun x => S x Fin.elim0)
  have him := image_closure_subset_closure_image
    (show Continuous f by unfold f inputFromVector; fun_prop) (Set.mem_image_of_mem f hv)
  apply closure_mono ?_ him
  rintro _ ⟨S, ⟨T, c, hc, he⟩, rfl⟩
  refine ⟨GadgetTensor.tensor T (GadgetNetwork.identity G 1), c, hc, ?_⟩
  funext y x
  simp only [GadgetTensor.tensor_matrix, GadgetNetwork.identity_matrix,
    GadgetTensor.matrixTensor, Matrix.smul_apply, smul_eq_mul, f, inputFromVector]
  rw [← he]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hx : x ∘ right 0 1 = x := by
    funext i
    exact congrArg x (Subsingleton.elim _ _)
  have hz : x ∘ left 0 1 = Fin.elim0 := Subsingleton.elim _ _
  rw [hx, hz]
  ring

/-- Exact scalar Gram for a prepared environment and one untouched input. -/
theorem inputFromVector_gram {n : ℕ} (v : Bits n → ℂ) :
    (inputFromVector v).conjTranspose * inputFromVector v =
      (∑ z, star (v z) * v z) • (1 : QMatrix 1) := by
  classical
  ext y x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, inputFromVector,
    Matrix.smul_apply, smul_eq_mul]
  rw [sum_bits_join]
  simp only [join_left, join_right, Matrix.one_apply, star_mul]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul]
  simp [eq_comm]

/-- The scalar Gram coefficient is strictly positive for every nonzero input
state; no normalization operation is added to the physical syntax. -/
theorem inputFromVector_scaled_isometry {n : ℕ} (v : Bits n → ℂ) (hv : v ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ (inputFromVector v).conjTranspose * inputFromVector v = (c : ℂ) • 1 := by
  let c := ∑ z, Complex.normSq (v z)
  have hc : 0 < c := by
    obtain ⟨z, hz⟩ : ∃ z, v z ≠ 0 := Function.ne_iff.mp hv
    apply Finset.sum_pos'
    · intro z hz
      exact Complex.normSq_nonneg _
    · exact ⟨z, Finset.mem_univ _, Complex.normSq_pos.mpr hz⟩
  refine ⟨c, hc, ?_⟩
  rw [inputFromVector_gram]
  congr 1
  simp [c, Complex.normSq_eq_conj_mul_self]

/-- The initial scaled-isometry condition is derived from actual circuit
unitarity and nonzero prepared ancillas. -/
theorem circuit_product_scaled_isometry {G : Library} {n : ℕ}
    (C : Circuit G (n+1)) (v : Bits n → ℂ) (hv : v ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      (C.eval * inputFromVector v).conjTranspose * (C.eval * inputFromVector v) = (c : ℂ) • 1 := by
  obtain ⟨c, hc, hg⟩ := inputFromVector_scaled_isometry v hv
  refine ⟨c, hc, ?_⟩
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (inputFromVector v).conjTranspose * (C.eval.conjTranspose * C.eval) * inputFromVector v := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [CircuitUnitarity.circuit_left_unitary, Matrix.mul_one, hg]

end AmplitudeNorm.CoherentMeasurementRecovery
