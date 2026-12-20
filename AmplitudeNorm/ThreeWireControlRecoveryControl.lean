import AmplitudeNorm.ThreeWireControlRecoveryFrame

/-! Full downstream control endpoints: actual nonlocal Lie direction plus unary
control imply three-wire control. The native-entangler normalizer implication
is deliberately not asserted by these theorems. -/
noncomputable section
namespace AmplitudeNorm.ThreeWireControlRecovery
open PauliCentralizer PauliAlgebra ConditionalHopping ThreeWireControlExtension
open CircuitUnitarity PhysicalFlowClosure FramedPhysicalPairing
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}

theorem atSite_lift (a : Fin n) (B : Matrix Bool Bool ℂ) :
    liftMatrix (unaryPort a) (atSite (0 : Fin 1) B) = atSite a B := by
  classical
  apply product_lift
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change Function.update (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) a B a = B
    simp
  · intro i hi
    have ha : i ≠ a := fun he => hi ⟨0, he.symm⟩
    simp [Function.update_of_ne ha]

theorem unary_atSite_trace (B : Matrix Bool Bool ℂ) :
    Matrix.trace (atSite (0 : Fin 1) B) = Matrix.trace B := by
  change (∑ x : Bits 1, _) = _
  rw [CompactUnary.sum_bits_cons]
  simp [atSite, productMatrix, Fin.prod_univ_succ, Matrix.trace, Fintype.sum_bool, add_comm]

theorem unary_axis_trace (B : Matrix Bool Bool ℂ) (hB : IsAxisFactor B) :
    Matrix.trace (atSite (0 : Fin 1) B) = 0 := by
  rw [unary_atSite_trace]
  rcases hB with rfl | rfl | rfl <;>
    norm_num [localX, localJ, z, lower, raise, Matrix.trace, Fintype.sum_bool,
      Matrix.single_apply, Matrix.diagonal_apply]

theorem unary_axis_real (B : Matrix Bool Bool ℂ) (hB : IsAxisFactor B) (y x : Bits 1) :
    (atSite (0 : Fin 1) B y x).im = 0 := by
  simp only [atSite, productMatrix, Fin.prod_univ_succ, Fin.prod_univ_zero]
  rcases hB with rfl | rfl | rfl <;>
    cases h0 : y 0 <;> cases h1 : x 0 <;>
    norm_num [localX, localJ, z, lower, raise, Matrix.single_apply,
      Matrix.diagonal_apply, h0, h1]

theorem local_axes_of_unary (L1 : LieSubalgebra ℝ (QMatrix 1))
    (Ln : LieSubalgebra ℝ (QMatrix n)) (h1 : RealControl L1)
    (hlift : ∀ (p : Fin 1 ↪ Fin n) (M : QMatrix 1), M ∈ L1 → liftMatrix p M ∈ Ln)
    (a : Fin n) (B : Matrix Bool Bool ℂ) (hB : IsAxisFactor B) : atSite a B ∈ Ln := by
  rw [← atSite_lift]
  exact hlift _ _ (h1 _ (unary_axis_trace B hB) (unary_axis_real B hB))

/-- Real promotion after a genuine nonlocal direction has been found, in one
fixed frame. No native-reality hypothesis is inferred or erased: the real
entry condition on this particular direction remains explicit. -/
theorem framed_real_three_of_nonlocal (D : DiagonalUnaryFrame) {G : Library} {k : ℕ}
    (h1 : RealControl (framedLie D G 1)) (M : QMatrix (1+k))
    (hM : M ∈ framedLie D G (1+k)) (hreal : ∀ y x, (M y x).im = 0)
    (hnonlocal : M ∉ localPauliSpace (1+k)) : RealControl (framedLie D G 3) := by
  have haxis := local_axes_of_unary _ _ h1 (fun p _ h => framed_lift D (k := k) p h)
  have hZ : ∀ i, Z (siteBit i) ∈ framedLie D G (1+k) := by
    intro i
    rw [← atSite_Z_eq]
    exact haxis i z (Or.inr (Or.inl rfl))
  have hX : ∀ i, X (siteBit i) ∈ framedLie D G (1+k) := by
    intro i
    rw [← atSite_X_eq]
    exact haxis i localX (Or.inl rfl)
  exact framed_real_three_of_unary_XX D h1
    (framed_pairXX_of_real_nonlocal D M hM hreal hnonlocal hZ hX)

/-- Complex promotion after a genuine nonlocal direction has been found. The
input matrix can be arbitrary complex, and no coefficient witness is supplied. -/
theorem physical_complex_three_of_nonlocal {G : Library} {k : ℕ}
    (h1 : ComplexControl (physicalLie G 1)) (M : QMatrix (1+k))
    (hM : M ∈ physicalLie G (1+k)) (hnonlocal : M ∉ localPauliSpace (1+k)) :
    ComplexControl (physicalLie G 3) := by
  have hr : RealControl (physicalLie G 1) := fun M ht _ => h1 M ht
  have haxis := local_axes_of_unary _ _ hr (fun p _ h => lift_generator (k := k) p h)
  have hZ : ∀ i, Z (siteBit i) ∈ physicalLie G (1+k) := by
    intro i
    rw [← atSite_Z_eq]
    exact haxis i z (Or.inr (Or.inl rfl))
  have hX : ∀ i, X (siteBit i) ∈ physicalLie G (1+k) := by
    intro i
    rw [← atSite_X_eq]
    exact haxis i localX (Or.inl rfl)
  have hiAxis (a : Fin (1+k)) (B : Matrix Bool Bool ℂ) (hB : IsAxisFactor B) :
      Complex.I • atSite a B ∈ physicalLie G (1+k) := by
    have h := lift_generator (k := k) (unaryPort a)
      (h1 (Complex.I • atSite (0 : Fin 1) B)
        (by rw [Matrix.trace_smul, unary_axis_trace B hB, smul_zero]))
    rwa [PhysicalFlowClosure.lift_smul, atSite_lift] at h
  apply physical_complex_three_of_unary_XX h1
  apply pairXX_of_complex_nonlocal M hM hnonlocal hZ hX
  · intro i
    rw [← atSite_Z_eq]
    exact hiAxis i z (Or.inr (Or.inl rfl))
  · intro i
    rw [← atSite_X_eq]
    exact hiAxis i localX (Or.inl rfl)

end AmplitudeNorm.ThreeWireControlRecovery
