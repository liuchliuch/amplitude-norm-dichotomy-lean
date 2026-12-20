import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic

/-! Coordinate lemmas for the three-qubit GHZ marginal argument.
These are ordinary complex linear algebra, not gadget basis changes. -/
noncomputable section
namespace AmplitudeNorm.CompactGHZ

/-- Every homogeneous binary quadratic over the complex numbers has a
nontrivial projective zero, including degenerate quadratics. -/
theorem homogeneous_quadratic_zero (a b c : ℂ) :
    ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ a*s^2 + b*s*t + c*t^2 = 0 := by
  by_cases ha : a = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha]⟩
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (b^2 - 4*a*c) (by norm_num : 0 < 2)
  refine ⟨(-b+d)/(2*a), 1, Or.inr one_ne_zero, ?_⟩
  field_simp
  linear_combination hd

/-- A pencil of two complex two-by-two matrices has a singular member at
some nonzero pair of homogeneous coordinates. -/
theorem pencil_singular (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ (s • A + t • B).det = 0 := by
  obtain ⟨s, t, hst, h⟩ := homogeneous_quadratic_zero A.det
    (A 0 0 * B 1 1 + B 0 0 * A 1 1 - A 0 1 * B 1 0 - B 0 1 * A 1 0) B.det
  refine ⟨s, t, hst, ?_⟩
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at *
  linear_combination h

/-- Every nonzero singular two-by-two matrix is an actual nonzero product
vector, not just a rank bound. -/
theorem singular_eq_product (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hne : M ≠ 0) (hdet : M.det = 0) :
    ∃ u v : Fin 2 → ℂ, u ≠ 0 ∧ v ≠ 0 ∧ ∀ i j, M i j = u i * v j := by
  have hp : ∃ i j, M i j ≠ 0 := by
    by_contra! h
    exact hne (by ext i j; exact h i j)
  obtain ⟨i₀, j₀, hp⟩ := hp
  have minors (i j : Fin 2) : M i j * M i₀ j₀ = M i j₀ * M i₀ j := by
    simp only [Matrix.det_fin_two] at hdet
    fin_cases i <;> fin_cases j <;> fin_cases i₀ <;> fin_cases j₀ <;>
      norm_num at * <;> first | (solve | ring) | linear_combination hdet | linear_combination -hdet
  refine ⟨fun i => M i j₀, fun j => M i₀ j / M i₀ j₀, ?_, ?_, ?_⟩
  · intro h
    exact hp (congrFun h i₀)
  · intro h
    have := congrFun h j₀
    simp [hp] at this
  · intro i j
    dsimp
    rw [← mul_div_assoc]
    exact (eq_div_iff hp).2 (minors i j)

/-- The two-dimensional Schmidt support contains a nonzero product vector.
The independence assumption is the ordinary mathematical independence of
its two coefficient matrices. -/
theorem independent_pencil_contains_product
    (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hAB : LinearIndependent ℂ ![A, B]) :
    ∃ (s t : ℂ) (u v : Fin 2 → ℂ),
      (s ≠ 0 ∨ t ≠ 0) ∧ u ≠ 0 ∧ v ≠ 0 ∧
      ∀ i j, s * A i j + t * B i j = u i * v j := by
  obtain ⟨s, t, hst, hdet⟩ := pencil_singular A B
  have hne : s • A + t • B ≠ 0 := by
    intro h
    have hsum : ∑ i : Fin 2, (![s, t] i) • (![A, B] i) = 0 := by
      simpa [Fin.sum_univ_two] using h
    have hz := Fintype.linearIndependent_iff.mp hAB ![s, t] hsum
    have hs : s = 0 := hz 0
    have ht : t = 0 := hz 1
    exact hst.elim (fun h => h hs) (fun h => h ht)
  obtain ⟨u, v, hu, hv, hprod⟩ := singular_eq_product (s • A + t • B) hne hdet
  exact ⟨s, t, u, v, hst, hu, hv, hprod⟩

/-- A nonzero scalar identity Gram matrix makes a finite family independent.
This supplies independence of Schmidt coefficient slices directly from a
maximally mixed first marginal, without a spectral-decomposition axiom. -/
theorem independent_of_scalar_gram {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (v : ι → κ → ℂ) (r : ℂ) (hr : r ≠ 0)
    (hgram : ∀ i l, ∑ j, v i j * star (v l j) = if i = l then r else 0) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg l
  have hzero : (∑ j, (∑ i, g i * v i j) * star (v l j)) = 0 := by
    have hpoint (j : κ) : ∑ i, g i * v i j = 0 := by
      simpa using congrFun hg j
    simp_rw [hpoint, zero_mul, Finset.sum_const_zero]
  have heq : (∑ j, (∑ i, g i * v i j) * star (v l j)) = g l * r := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, hgram]
    simp
  rw [heq] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right hr

end AmplitudeNorm.CompactGHZ
