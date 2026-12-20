import AmplitudeNorm.ClosedSubgroupLie
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import AmplitudeNorm.MatrixUnitControl
import AmplitudeNorm.SpecialLinearGeneration

/-! From actual infinitesimal matrix controls to special-linear containment.
These theorems do not assert that a physical gate family supplies the controls. -/
namespace AmplitudeNorm.PhysicalControlIntegration
open Matrix Matrix.SpecialLinearGroup
open AmplitudeNorm.ClosedSubgroupLie
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]

/-- A real matrix-unit generator supplies every real elementary transvection. -/
theorem real_transvection_mem (H : Subgroup (Matrix n n ℝ)ˣ)
    (hH : IsClosed (H : Set (Matrix n n ℝ)ˣ)) {i j : n} (hij : i ≠ j)
    (hE : Matrix.single i j (1 : ℝ) ∈ closedMatrixLieSubalgebra H hH) (t : ℝ) :
    toGL (SpecialLinearGroup.transvection hij t) ∈ H := by
  obtain ⟨u, hu, he⟩ := (mem_closedMatrixLieSubalgebra_iff H hH _).mp hE t
  have heq : u = toGL (SpecialLinearGroup.transvection hij t) := by
    apply Units.ext
    rw [he, SpecialLinearGeneration.exp_smul_single hij t]
    rfl
  simpa only [heq] using hu

/-- Genuine closed-GL integration of complete real matrix-unit controls. -/
theorem real_sl_le_of_units (H : Subgroup (Matrix n n ℝ)ˣ)
    (hH : IsClosed (H : Set (Matrix n n ℝ)ˣ))
    (hE : ∀ i j, i ≠ j → Matrix.single i j (1 : ℝ) ∈ closedMatrixLieSubalgebra H hH) :
    (toGL : SpecialLinearGroup n ℝ →* (Matrix n n ℝ)ˣ).range ≤ H := by
  apply SpecialLinearGeneration.range_le_of_transvections toGL H
  intro i j hij t
  exact real_transvection_mem H hH hij (hE i j hij) t

/-- Connected oriented real edge controls suffice; diagonal controls follow by brackets. -/
theorem real_sl_le_of_connected (H : Subgroup (Matrix n n ℝ)ˣ)
    (hH : IsClosed (H : Set (Matrix n n ℝ)ˣ))
    (G : SimpleGraph n) (hG : G.Connected)
    (hE : ∀ i j, G.Adj i j → Matrix.single i j (1 : ℝ) ∈ closedMatrixLieSubalgebra H hH) :
    (toGL : SpecialLinearGroup n ℝ →* (Matrix n n ℝ)ˣ).range ≤ H :=
  real_sl_le_of_units H hH
    (MatrixUnitControl.single_mem_of_preconnected _ G hG.preconnected hE)

/-- Two real directions, E and iE, give arbitrary complex coefficients without
assuming closure under complex scalar multiplication. -/
theorem complex_single_mem (L : LieSubalgebra ℝ (Matrix n n ℂ)) (i j : n)
    (hE : Matrix.single i j (1 : ℂ) ∈ L)
    (hI : Matrix.single i j Complex.I ∈ L) (z : ℂ) : Matrix.single i j z ∈ L := by
  have h := L.add_mem (L.smul_mem z.re hE) (L.smul_mem z.im hI)
  simpa [Matrix.smul_single, ← Matrix.single_add, Complex.real_smul,
    Complex.re_add_im] using h

/-- Complex transvections follow from membership in the real generator algebra. -/
theorem complex_transvection_mem (H : Subgroup (Matrix n n ℂ)ˣ)
    (hH : IsClosed (H : Set (Matrix n n ℂ)ˣ)) {i j : n} (hij : i ≠ j) (z : ℂ)
    (hE : Matrix.single i j z ∈ closedMatrixLieSubalgebra H hH) :
    toGL (SpecialLinearGroup.transvection hij z) ∈ H := by
  obtain ⟨u, hu, he⟩ := (mem_closedMatrixLieSubalgebra_iff H hH _).mp hE 1
  have heq : u = toGL (SpecialLinearGroup.transvection hij z) := by
    apply Units.ext
    change (u : Matrix n n ℂ) = 1 + Matrix.single i j z
    simpa only [one_smul, SpecialLinearGeneration.exp_single hij z] using he
  simpa only [heq] using hu

/-- Genuine complex SL containment from two real control directions per unit. -/
theorem complex_sl_le_of_units (H : Subgroup (Matrix n n ℂ)ˣ)
    (hH : IsClosed (H : Set (Matrix n n ℂ)ˣ))
    (hE : ∀ i j, i ≠ j → Matrix.single i j (1 : ℂ) ∈ closedMatrixLieSubalgebra H hH)
    (hI : ∀ i j, i ≠ j → Matrix.single i j Complex.I ∈ closedMatrixLieSubalgebra H hH) :
    (toGL : SpecialLinearGroup n ℂ →* (Matrix n n ℂ)ˣ).range ≤ H := by
  apply SpecialLinearGeneration.range_le_of_transvections toGL H
  intro i j hij z
  exact complex_transvection_mem H hH hij z
    (complex_single_mem _ i j (hE i j hij) (hI i j hij) z)

/-- Complex-coefficient matrix units propagate by real Lie brackets along walks. -/
theorem complex_single_mem_of_walk (L : LieSubalgebra ℝ (Matrix n n ℂ))
    (G : SimpleGraph n)
    (hedge : ∀ i j, G.Adj i j → ∀ z : ℂ, Matrix.single i j z ∈ L)
    {i j : n} (p : G.Walk i j) (hij : i ≠ j) (z : ℂ) : Matrix.single i j z ∈ L := by
  induction p generalizing z with
  | nil => exact (hij rfl).elim
  | @cons i k j hik p ih =>
    by_cases hkj : k = j
    · subst k
      exact hedge i j hik z
    · have hb : ⁅Matrix.single i k z, Matrix.single k j (1 : ℂ)⁆ = Matrix.single i j z := by
        change Matrix.single i k z * Matrix.single k j 1 -
          Matrix.single k j 1 * Matrix.single i k z = _
        simp [Matrix.single_mul_single_of_ne, Ne.symm hij]
      rw [← hb]
      exact L.lie_mem (hedge i k hik z) (ih hkj 1)

/-- A connected transition graph with both real directions E and iE on each
oriented edge gives the full complex special linear group. -/
theorem complex_sl_le_of_connected (H : Subgroup (Matrix n n ℂ)ˣ)
    (hH : IsClosed (H : Set (Matrix n n ℂ)ˣ))
    (G : SimpleGraph n) (hG : G.Connected)
    (hE : ∀ i j, G.Adj i j → Matrix.single i j (1 : ℂ) ∈ closedMatrixLieSubalgebra H hH)
    (hI : ∀ i j, G.Adj i j → Matrix.single i j Complex.I ∈ closedMatrixLieSubalgebra H hH) :
    (toGL : SpecialLinearGroup n ℂ →* (Matrix n n ℂ)ˣ).range ≤ H := by
  apply SpecialLinearGeneration.range_le_of_transvections toGL H
  intro i j hij z
  apply complex_transvection_mem H hH hij z
  obtain ⟨p⟩ := hG.preconnected i j
  exact complex_single_mem_of_walk _ G
    (fun i j h z => complex_single_mem _ i j (hE i j h) (hI i j h) z) p hij z

/-- A diagonal spectral gap converts symmetric hopping into its antisymmetric partner. -/
theorem diagonal_hopping_bracket (d : n → ℝ) (i j : n) :
    ⁅Matrix.diagonal d, Matrix.single i j (1 : ℝ) + Matrix.single j i 1⁆ =
      (d i - d j) • (Matrix.single i j (1 : ℝ) - Matrix.single j i 1) := by
  change Matrix.diagonal d * _ - _ * Matrix.diagonal d = _
  ext a b
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
  by_cases hia : i = a <;> by_cases hja : j = a <;>
    by_cases hib : i = b <;> by_cases hjb : j = b <;> simp_all <;> ring

/-- A genuine generator extraction: diagonal filtering with a nonzero spectral gap
and symmetric hopping supplies both directed matrix-unit generators. -/
theorem real_units_of_diagonal_hopping (L : LieSubalgebra ℝ (Matrix n n ℝ))
    (d : n → ℝ) (i j : n) (hgap : d i ≠ d j)
    (hd : Matrix.diagonal d ∈ L)
    (hs : Matrix.single i j (1 : ℝ) + Matrix.single j i 1 ∈ L) :
    Matrix.single i j (1 : ℝ) ∈ L ∧ Matrix.single j i (1 : ℝ) ∈ L := by
  have hb := L.lie_mem hd hs
  rw [diagonal_hopping_bracket] at hb
  have hgap' : d i - d j ≠ 0 := sub_ne_zero.mpr hgap
  have ha : Matrix.single i j (1 : ℝ) - Matrix.single j i 1 ∈ L := by
    simpa [smul_smul, inv_mul_cancel₀ hgap'] using L.smul_mem (d i - d j)⁻¹ hb
  constructor
  · have h := L.smul_mem (1 / 2 : ℝ) (L.add_mem hs ha)
    convert h using 1 <;> module
  · have h := L.smul_mem (1 / 2 : ℝ) (L.sub_mem hs ha)
    convert h using 1 <;> module

/-- Connected hopping and a separating diagonal generator force actual real SL
containment. The diagonal may be chosen trace-zero; no trace assumption is needed here. -/
theorem real_sl_le_of_diagonal_hopping (H : Subgroup (Matrix n n ℝ)ˣ)
    (hH : IsClosed (H : Set (Matrix n n ℝ)ˣ))
    (G : SimpleGraph n) (hG : G.Connected) (d : n → ℝ)
    (hd : Matrix.diagonal d ∈ closedMatrixLieSubalgebra H hH)
    (hgap : ∀ i j, G.Adj i j → d i ≠ d j)
    (hs : ∀ i j, G.Adj i j →
      Matrix.single i j (1 : ℝ) + Matrix.single j i 1 ∈ closedMatrixLieSubalgebra H hH) :
    (toGL : SpecialLinearGroup n ℝ →* (Matrix n n ℝ)ˣ).range ≤ H := by
  apply real_sl_le_of_connected H hH G hG
  intro i j hij
  exact (real_units_of_diagonal_hopping _ d i j (hgap i j hij) hd (hs i j hij)).1

/-- Concrete positive diagonal filters are the analytic flow of a diagonal generator. -/
theorem exp_real_diagonal (d : n → ℝ) (t : ℝ) :
    NormedSpace.exp (t • Matrix.diagonal d) = Matrix.diagonal (fun i => Real.exp (t * d i)) := by
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  ext i
  simp [Pi.exp_def, ← Real.exp_eq_exp_ℝ]

/-- A supplied family of positive diagonal filters yields its actual infinitesimal
generator. The hypothesis requires all real parameters, not merely a single filter. -/
theorem diagonal_generator_of_positive_filters (H : Subgroup (Matrix n n ℝ)ˣ)
    (hH : IsClosed (H : Set (Matrix n n ℝ)ˣ)) (d : n → ℝ)
    (hfilter : ∀ t : ℝ, ∃ u ∈ H,
      (u : Matrix n n ℝ) = Matrix.diagonal (fun i => Real.exp (t * d i))) :
    Matrix.diagonal d ∈ closedMatrixLieSubalgebra H hH := by
  rw [mem_closedMatrixLieSubalgebra_iff]
  intro t
  simpa only [exp_real_diagonal] using hfilter t

/-- Explicit positive-filter plus hopping control criterion, with genuine group
integration. Availability of the continuous filter and hopping controls remains explicit. -/
theorem real_sl_le_of_positive_filters_hopping (H : Subgroup (Matrix n n ℝ)ˣ)
    (hH : IsClosed (H : Set (Matrix n n ℝ)ˣ))
    (G : SimpleGraph n) (hG : G.Connected) (d : n → ℝ)
    (hfilter : ∀ t : ℝ, ∃ u ∈ H,
      (u : Matrix n n ℝ) = Matrix.diagonal (fun i => Real.exp (t * d i)))
    (hgap : ∀ i j, G.Adj i j → d i ≠ d j)
    (hs : ∀ i j, G.Adj i j →
      Matrix.single i j (1 : ℝ) + Matrix.single j i 1 ∈ closedMatrixLieSubalgebra H hH) :
    (toGL : SpecialLinearGroup n ℝ →* (Matrix n n ℝ)ˣ).range ≤ H :=
  real_sl_le_of_diagonal_hopping H hH G hG d
    (diagonal_generator_of_positive_filters H hH d hfilter) hgap hs

end AmplitudeNorm.PhysicalControlIntegration
