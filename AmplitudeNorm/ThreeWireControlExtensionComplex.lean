import AmplitudeNorm.ThreeWireControlExtension

namespace AmplitudeNorm.ThreeWireControlExtension
open ThreeWireControlExtensionMasks CircuitUnitarity PhysicalFlowClosure
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable def localZ {n : ℕ} (a : Fin n) : QMatrix n :=
  Matrix.diagonal (fun x => if x a then (-1 : ℂ) else 1)

theorem lift_localZ {m n : ℕ} (p : Fin m ↪ Fin n) (a : Fin m) :
    liftMatrix p (localZ a) = localZ (p a) := lift_diagonal p _

theorem localZ3_trace : Matrix.trace (localZ (0 : Fin 3)) = 0 := by
  simp only [localZ,Matrix.trace_diagonal]
  rw [CompactUnary.sum_bits_cons]
  simp

theorem diagonal_single_bracket {n : ℕ} (d : Bits n → ℂ) (y x : Bits n) :
    ⁅Matrix.diagonal d,Matrix.single y x (1 : ℂ)⁆ = Matrix.single y x (d y-d x) := by
  change Matrix.diagonal d * Matrix.single y x 1 - Matrix.single y x 1 * Matrix.diagonal d = _
  ext u v
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.sub_apply,Matrix.single_apply]
  by_cases hy : y=u <;> by_cases hx : x=v <;> simp_all

theorem imaginary_localZ_bracket {n : ℕ} (a : Fin n) (y x : Bits n) (ha : y a ≠ x a) :
    ⁅Complex.I • localZ a, Matrix.single y x (1 : ℂ)⁆ =
      (if y a then (-2 : ℝ) else 2) • Matrix.single y x Complex.I := by
  rw [localZ,← Matrix.diagonal_smul,diagonal_single_bracket,Matrix.smul_single]
  congr 1
  cases hy : y a <;> cases hx : x a <;> simp_all [Complex.real_smul] <;> ring

/-- Full complex three-wire control supplies iZ independently of the real controls. -/
theorem complex_imaginary_units_six (L3 : LieSubalgebra ℝ (QMatrix 3)) (L6 : LieSubalgebra ℝ (QMatrix 6))
    (h3 : ComplexControl L3)
    (hlift : ∀ (p : Fin 3 ↪ Fin 6) (X : QMatrix 3), X ∈ L3 → liftMatrix p X ∈ L6)
    (y x : Bits 6) (hyx : y ≠ x) : Matrix.single y x Complex.I ∈ L6 := by
  have hE : Matrix.single y x (1 : ℂ) ∈ L6 := real_units_six L3 L6 (fun M h _ => h3 M h) hlift y x hyx
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hyx
  obtain ⟨b,hab⟩ := exists_other a
  obtain ⟨c,hac,hbc⟩ := exists_third a b
  have hZ3 : Complex.I • localZ (0 : Fin 3) ∈ L3 := h3 _ (by rw [Matrix.trace_smul,localZ3_trace,smul_zero])
  have hZ : Complex.I • localZ a ∈ L6 := by
    simpa only [lift_smul,lift_localZ,triplePorts_zero] using
      hlift (triplePorts a b c hab hac hbc) _ hZ3
  have h := L6.lie_mem hZ hE
  rw [imaginary_localZ_bracket a y x ha] at h
  have hh := L6.smul_mem (if y a then (-1/2 : ℝ) else 1/2) h
  have hc : (if y a then (-1/2 : ℝ) else 1/2) * (if y a then (-2 : ℝ) else 2) = 1 := by
    cases y a <;> norm_num
  simpa only [smul_smul,hc,one_smul] using hh

theorem physical_complex_units {G : Library} (h3 : ComplexControl (physicalLie G 3)) :
    (∀ y x : Bits 6, y ≠ x → Matrix.single y x (1 : ℂ) ∈ physicalLie G 6) ∧
    (∀ y x : Bits 6, y ≠ x → Matrix.single y x Complex.I ∈ physicalLie G 6) :=
  ⟨physical_real_units (fun M h _ => h3 M h),
   complex_imaginary_units_six _ _ h3 (fun p X hX => lift_generator (k := 3) p hX)⟩

theorem framed_complex_units (D : DiagonalUnaryFrame) {G : Library}
    (h3 : ComplexControl (FramedPhysicalPairing.framedLie D G 3)) :
    (∀ y x : Bits 6, y ≠ x → Matrix.single y x (1 : ℂ) ∈ FramedPhysicalPairing.framedLie D G 6) ∧
    (∀ y x : Bits 6, y ≠ x → Matrix.single y x Complex.I ∈ FramedPhysicalPairing.framedLie D G 6) :=
  ⟨framed_real_units D (fun M h _ => h3 M h),
   complex_imaginary_units_six _ _ h3 (fun p X hX => framed_lift D (k := 3) p hX)⟩

end AmplitudeNorm.ThreeWireControlExtension
