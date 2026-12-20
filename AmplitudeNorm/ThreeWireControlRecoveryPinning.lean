import AmplitudeNorm.ThreeWireControlRecoveryExpansion
import AmplitudeNorm.ThreeWireControlExtension

/-! Genuine computational pinning of tensor nilpotent flows. We first select a
signed local adjoint weight, so exponentiation truncates exactly. This avoids
the false claim that arbitrary compression commutes with exponentiation. -/
noncomputable section
namespace AmplitudeNorm.ThreeWireControlRecovery
open ConditionalHopping CircuitUnitarity PhysicalFlowClosure PhysicalBoundaryFlows
open ThreeWireControlExtensionMasks
attribute [local instance 100] LieRing.ofAssociativeRing
variable {m n : ℕ}

/-- A nilpotent tensor factor makes the whole product square zero. -/
theorem productMatrix_square_zero (A : Fin n → Matrix Bool Bool ℂ)
    (j : Fin n) (hj : A j * A j = 0) : productMatrix A * productMatrix A = 0 := by
  rw [productMatrix_mul]
  ext y x
  change (∏ i, (A i * A i) (y i) (x i)) = 0
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp only [hj, Matrix.zero_apply]

/-- Pinning spectators at zero evaluates each spectator factor at (0,0).
The displayed normalization is exact, with no independent gadget scalars. -/
theorem pin_product (p : Fin m ↪ Fin n) (A : Fin n → Matrix Bool Bool ℂ)
    (hoff : ∀ i, i ∉ Set.range p → A i false false = 1) :
    pinMatrix p (fun _ => false) (productMatrix A) = productMatrix (A ∘ p) := by
  classical
  ext y x
  change (∏ i, A i (fillPorts p (fun _ => false) y i)
    (fillPorts p (fun _ => false) x i)) = ∏ j, A (p j) (y j) (x j)
  rw [ProductMachineSemantics.product_split p
    (fun i b => A i (fillPorts p (fun _ => false) y i) b)
    (fillPorts p (fun _ => false) x)]
  have houtside : ProductMachineSemantics.outsideProduct p
      (fun i b => A i (fillPorts p (fun _ => false) y i) b)
      (fillPorts p (fun _ => false) x) = 1 := by
    unfold ProductMachineSemantics.outsideProduct
    apply Finset.prod_eq_one
    intro i hi
    have ho : i ∉ Set.range p := by simpa using hi
    change A i (fillPorts p (fun _ => false) y i) (fillPorts p (fun _ => false) x i) = 1
    rw [fillPorts_off_port _ _ _ _ ho, fillPorts_off_port _ _ _ _ ho]
    exact hoff i ho
  rw [houtside]
  simp only [fillPorts_on_port, one_mul]

/-- An actual nilpotent tensor flow descends to its live wires by literal
computational preparation/postselection, preserving the forward closure. -/
theorem pin_product_generator {G : Library} (p : Fin m ↪ Fin n)
    (A : Fin n → Matrix Bool Bool ℂ)
    (hA : productMatrix A ∈ physicalLie G n)
    (hoff : ∀ i, i ∉ Set.range p → A i false false = 1)
    (j : Fin m) (hj : A (p j) * A (p j) = 0) :
    productMatrix (A ∘ p) ∈ physicalLie G m := by
  have hfull := productMatrix_square_zero A (p j) hj
  have hsmall := productMatrix_square_zero (A ∘ p) j hj
  have hp := pin_product p A hoff
  have h := pin_nilpotent_generator p (fun _ => false) hA hfull (by rw [hp]; exact hsmall)
  rwa [hp] at h

def localX : Matrix Bool Bool ℂ := lower + raise

def lowerX : QMatrix 2 := productMatrix ![lower, localX]
def pairXX : QMatrix 2 := productMatrix (fun _ => localX)

theorem lowerX_add_adjoint : lowerX + lowerX.conjTranspose = pairXX := by
  ext y x
  simp only [lowerX, pairXX, productMatrix, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Matrix.add_apply, Matrix.conjTranspose_apply]
  cases h0 : y 0 <;> cases h1 : x 0 <;> cases h2 : y 1 <;> cases h3 : x 1 <;>
    norm_num [localX, lower, raise, Matrix.single_apply, h0, h1, h2, h3]

/-- Once a signed nilpotent pair is obtained by actual pinning, adding its
adjoint produces the full two-wire XX flow, with both time directions. -/
theorem pairXX_of_lowerX {G : Library} (h : lowerX ∈ physicalLie G 2) :
    pairXX ∈ physicalLie G 2 := by
  rw [← lowerX_add_adjoint]
  exact (physicalLie G 2).add_mem h (PhysicalTensorFlows.adjoint_generator h)

/-- Exact spectator-pinning endpoint. Only the two displayed live factors and
unit computational spectator amplitudes are required. -/
theorem pairXX_of_pinned_product {G : Library} (p : Fin 2 ↪ Fin n)
    (A : Fin n → Matrix Bool Bool ℂ) (hA : productMatrix A ∈ physicalLie G n)
    (h0 : A (p 0) = lower) (h1 : A (p 1) = localX)
    (hoff : ∀ i, i ∉ Set.range p → A i false false = 1) :
    pairXX ∈ physicalLie G 2 := by
  apply pairXX_of_lowerX
  have hz : A (p 0) * A (p 0) = 0 := by
    rw [h0]
    ext y x
    cases y <;> cases x <;> norm_num [lower, Matrix.mul_apply, Matrix.single_apply]
  have h := pin_product_generator p A hA hoff 0 hz
  have he : A ∘ p = ![lower, localX] := by
    funext i
    fin_cases i <;> simp_all
  simpa only [he, lowerX] using h

end AmplitudeNorm.ThreeWireControlRecovery
