import AmplitudeNorm.ThreeWireControlRecoveryTensorBridge

/-! Complex three-wire generation from unary complex control and a real XX
flow. Imaginary off-diagonal directions are manufactured by local iZ brackets. -/
noncomputable section
namespace AmplitudeNorm.ThreeWireControlRecovery
open ThreeWireControlExtension ThreeWireControlExtensionMasks CircuitUnitarity PhysicalFlowClosure
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}

theorem imaginary_units_of_local_iZ (L : LieSubalgebra ℝ (QMatrix n))
    (hE : ∀ y x, y ≠ x → Matrix.single y x (1 : ℂ) ∈ L)
    (hZ : ∀ a, Complex.I • ThreeWireControlExtension.localZ a ∈ L)
    (y x : Bits n) (hyx : y ≠ x) : Matrix.single y x Complex.I ∈ L := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hyx
  have h := L.lie_mem (hZ a) (hE y x hyx)
  rw [imaginary_localZ_bracket a y x ha] at h
  have hh := L.smul_mem (if y a then (-1/2 : ℝ) else 1/2) h
  have hc : (if y a then (-1/2 : ℝ) else 1/2) * (if y a then (-2 : ℝ) else 2) = 1 := by
    cases y a <;> norm_num
  simpa only [smul_smul, hc, one_smul] using hh

/-- Complete complex matrix-unit control spans all traceless matrices while
the containing Lie algebra remains a real Lie algebra. -/
theorem complexControl_of_units (L : LieSubalgebra ℝ (QMatrix n))
    (hunit : ∀ y x, y ≠ x → ∀ c : ℂ, Matrix.single y x c ∈ L) : ComplexControl L := by
  intro M htrace
  let a : Bits n := fun _ => false
  have hdiff : ∀ i (c : ℂ), Matrix.single i i c - Matrix.single a a c ∈ L := by
    intro i c
    by_cases hi : i = a
    · subst i; simp
    have h := L.lie_mem (hunit i a hi c) (hunit a i (Ne.symm hi) 1)
    have he : ⁅Matrix.single i a c, Matrix.single a i (1 : ℂ)⁆ =
        Matrix.single i i c - Matrix.single a a c := by
      change Matrix.single i a c * Matrix.single a i 1 - Matrix.single a i 1 * Matrix.single i a c = _
      simp
    rwa [he] at h
  have hd : Matrix.diagonal (Matrix.diag M) ∈ L := by
    have hs : (∑ i, (Matrix.single i i (M i i) - Matrix.single a a (M i i))) ∈ L :=
      L.sum_mem (fun i _ => hdiff i (M i i))
    have heq : (∑ i, Matrix.single a a (M i i)) = 0 := by
      calc
        _ = Matrix.single a a (∑ i, M i i) := by
          exact (map_sum (Matrix.singleLinearMap ℂ a a) (fun i => M i i) Finset.univ).symm
        _ = 0 := by
          change Matrix.single a a (Matrix.trace M) = 0
          simp [htrace]
    change Matrix.diagonal (fun i => M i i) ∈ L
    simpa [Finset.sum_sub_distrib, Matrix.sum_single_eq_diagonal, heq] using hs
  have ho : M - Matrix.diagonal (Matrix.diag M) ∈ L := by
    rw [Matrix.matrix_eq_sum_single (M - Matrix.diagonal (Matrix.diag M))]
    apply L.sum_mem
    intro i hi
    apply L.sum_mem
    intro j hj
    by_cases hij : i = j
    · subst j; simp
    · simp only [Matrix.sub_apply, Matrix.diagonal, Matrix.of_apply, if_neg hij, sub_zero]
      exact hunit i j hij (M i j)
  simpa using L.add_mem ho hd

theorem localZ1_trace : Matrix.trace (ThreeWireControlExtension.localZ (0 : Fin 1)) = 0 := by
  simp only [ThreeWireControlExtension.localZ, Matrix.trace_diagonal]
  rw [CompactUnary.sum_bits_cons]
  simp

/-- Complex unary control plus a genuine real XX flow suffice for all complex
three-wire directions; imaginary XX need not be separately postulated. -/
theorem complex_three_of_unary_XX
    (L1 : LieSubalgebra ℝ (QMatrix 1)) (L2 : LieSubalgebra ℝ (QMatrix 2))
    (L3 : LieSubalgebra ℝ (QMatrix 3)) (h1 : ComplexControl L1)
    (hXX : pairXX ∈ L2)
    (hlift12 : ∀ (p : Fin 1 ↪ Fin 2) (M : QMatrix 1), M ∈ L1 → liftMatrix p M ∈ L2)
    (hlift13 : ∀ (p : Fin 1 ↪ Fin 3) (M : QMatrix 1), M ∈ L1 → liftMatrix p M ∈ L3)
    (hlift23 : ∀ (p : Fin 2 ↪ Fin 3) (M : QMatrix 2), M ∈ L2 → liftMatrix p M ∈ L3) :
    ComplexControl L3 := by
  have hreal : RealControl L1 := fun M h _ => h1 M h
  have hE := units_of_pairXX L2 L3 (flips_of_unary L1 L2 hreal hlift12)
    (flips_of_unary L1 L3 hreal hlift13) hXX hlift23
  have hZ : ∀ a : Fin 3, Complex.I • ThreeWireControlExtension.localZ a ∈ L3 := by
    intro a
    have h := hlift13 (unaryPort a) _
      (h1 (Complex.I • ThreeWireControlExtension.localZ 0)
        (by rw [Matrix.trace_smul, localZ1_trace, smul_zero]))
    rw [PhysicalFlowClosure.lift_smul, lift_localZ] at h
    exact h
  apply complexControl_of_units
  intro y x hyx c
  exact PhysicalControlIntegration.complex_single_mem L3 y x (hE y x hyx)
    (imaginary_units_of_local_iZ L3 hE hZ y x hyx) c

theorem physical_complex_three_of_unary_XX {G : Library}
    (h1 : ComplexControl (physicalLie G 1)) (hXX : pairXX ∈ physicalLie G 2) :
    ComplexControl (physicalLie G 3) :=
  complex_three_of_unary_XX _ _ _ h1 hXX
    (fun p _ h => lift_generator (k := 1) p h)
    (fun p _ h => lift_generator (k := 2) p h)
    (fun p _ h => lift_generator (k := 1) p h)

end AmplitudeNorm.ThreeWireControlRecovery
