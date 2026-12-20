import AmplitudeNorm.RealLieComplexification
import AmplitudeNorm.RealProjectiveNormalizer

namespace AmplitudeNorm.ClosedGroupComplexAlternative
open Matrix ClosedSubgroupLie
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

noncomputable local instance : NormedAlgebra ℝ (Matrix ι ι ℂ) where
  norm_smul_le := by
    intro r M
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simpa using norm_smul_le (r : ℂ) M
noncomputable local instance : NormedAlgebra ℚ (Matrix ι ι ℂ) :=
  NormedAlgebra.restrictScalars ℚ ℝ (Matrix ι ι ℂ)

theorem conjugate_generator (H : Subgroup (Matrix ι ι ℂ)ˣ)
    (hH : IsClosed (H : Set (Matrix ι ι ℂ)ˣ)) (g : (Matrix ι ι ℂ)ˣ) (hg : g ∈ H)
    {X : Matrix ι ι ℂ} (hX : X ∈ closedMatrixLieSubalgebra H hH) :
    (g : Matrix ι ι ℂ)*X*(↑g⁻¹ : Matrix ι ι ℂ) ∈ closedMatrixLieSubalgebra H hH := by
  rw [mem_closedMatrixLieSubalgebra_iff] at hX ⊢
  intro t
  obtain ⟨u,hu,he⟩ := hX t
  refine ⟨g*u*g⁻¹,H.mul_mem (H.mul_mem hg hu) (H.inv_mem hg),?_⟩
  have hs : t • ((g : Matrix ι ι ℂ)*X*(↑g⁻¹ : Matrix ι ι ℂ)) =
      (g : Matrix ι ι ℂ)*(t • X)*(↑g⁻¹ : Matrix ι ι ℂ) := by
    simp [smul_mul_assoc,mul_smul_comm]
  rw [hs,NormedSpace.exp_units_conj,Units.val_mul,Units.val_mul,he]

theorem trace_conjugate (g : (Matrix ι ι ℂ)ˣ) (X : Matrix ι ι ℂ) :
    Matrix.trace ((g : Matrix ι ι ℂ)*X*(↑g⁻¹ : Matrix ι ι ℂ)) = Matrix.trace X := by
  rw [Matrix.trace_mul_comm,← mul_assoc]
  simp

/-- Either the genuine closed group contains complex SL, or every one of its
adjoint images of a real offdiagonal unit is entrywise real. -/
theorem complex_SL_or_real_adjoint (H : Subgroup (Matrix ι ι ℂ)ˣ)
    (hH : IsClosed (H : Set (Matrix ι ι ℂ)ˣ))
    (hE : ∀ i j, i ≠ j → Matrix.single i j (1 : ℂ) ∈ closedMatrixLieSubalgebra H hH) :
    (Matrix.SpecialLinearGroup.toGL : SpecialLinearGroup ι ℂ →* (Matrix ι ι ℂ)ˣ).range ≤ H ∨
    ∀ g : (Matrix ι ι ℂ)ˣ, g ∈ H → ∀ i j : ι, i ≠ j → ∀ a b : ι,
      (((g : Matrix ι ι ℂ)*Matrix.single i j 1*(↑g⁻¹ : Matrix ι ι ℂ) : Matrix ι ι ℂ) a b).im = 0 := by
  classical
  by_cases hn : ∃ M : Matrix ι ι ℂ, M ∈ closedMatrixLieSubalgebra H hH ∧
      Matrix.trace M = 0 ∧ ∃ i j, (M i j).im ≠ 0
  · obtain ⟨M,hM,htr,hn⟩ := hn
    exact Or.inl (PhysicalControlIntegration.complex_sl_le_of_units H hH hE
      (RealLieComplexification.complexification _ hE hM htr hn))
  · right
    intro g hg i j hij a b
    by_contra hab
    apply hn
    refine ⟨(g : Matrix ι ι ℂ)*Matrix.single i j 1*(↑g⁻¹ : Matrix ι ι ℂ),
      conjugate_generator H hH g hg (hE i j hij),?_,a,b,hab⟩
    rw [trace_conjugate]
    exact Matrix.trace_single_eq_of_ne i j 1 hij

/-- Group containment supplies the genuine real matrix-unit generators via
literal transvection exponentials, so the frame need not be chosen twice. -/
theorem real_units_of_real_SL (H : Subgroup (Matrix ι ι ℂ)ˣ)
    (hH : IsClosed (H : Set (Matrix ι ι ℂ)ˣ))
    (hSL : (RealComplexControlIntegration.realSLtoComplexGL (ι := ι)).range ≤ H)
    (i j : ι) (hij : i ≠ j) : Matrix.single i j (1 : ℂ) ∈ closedMatrixLieSubalgebra H hH := by
  rw [mem_closedMatrixLieSubalgebra_iff]
  intro t
  let g := Matrix.SpecialLinearGroup.transvection hij t
  refine ⟨RealComplexControlIntegration.realSLtoComplexGL g,hSL ⟨g,rfl⟩,?_⟩
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ),SpecialLinearGeneration.exp_smul_single hij]
  change (1 + Matrix.single i j t).map Complex.ofReal = 1 + Matrix.single i j (t : ℂ)
  ext a b
  simp only [Matrix.map_apply,Matrix.add_apply,Matrix.single_apply,Matrix.one_apply]
  split_ifs <;> simp

/-- The closed-group classification used by the actual sector compiler.
It includes disconnected group elements, through their adjoint action. -/
theorem complex_SL_or_projectively_real (H : Subgroup (Matrix ι ι ℂ)ˣ)
    (hH : IsClosed (H : Set (Matrix ι ι ℂ)ˣ))
    (hSL : (RealComplexControlIntegration.realSLtoComplexGL (ι := ι)).range ≤ H) :
    (Matrix.SpecialLinearGroup.toGL : SpecialLinearGroup ι ℂ →* (Matrix ι ι ℂ)ˣ).range ≤ H ∨
    ∀ g : (Matrix ι ι ℂ)ˣ, g ∈ H → ∃ c : ℂ, c ≠ 0 ∧
      ∀ i j, (c*(g : Matrix ι ι ℂ) i j).im = 0 := by
  rcases complex_SL_or_real_adjoint H hH (real_units_of_real_SL H hH hSL) with h | h
  · exact Or.inl h
  · exact Or.inr (fun g hg => RealProjectiveNormalizer.projectively_real g (h g hg))

/-- The same alternative retains an algebraic normalization for every actual
algebraic matrix rather than using an arbitrary phase. -/
theorem complex_SL_or_algebraically_real (H : Subgroup (Matrix ι ι ℂ)ˣ)
    (hH : IsClosed (H : Set (Matrix ι ι ℂ)ˣ))
    (hSL : (RealComplexControlIntegration.realSLtoComplexGL (ι := ι)).range ≤ H) :
    (Matrix.SpecialLinearGroup.toGL : SpecialLinearGroup ι ℂ →* (Matrix ι ι ℂ)ˣ).range ≤ H ∨
    ∀ g : (Matrix ι ι ℂ)ˣ, g ∈ H → (∀ i j, IsAlgebraic ℚ ((g : Matrix ι ι ℂ) i j)) →
      ∃ c : ℂ, c ≠ 0 ∧ IsAlgebraic ℚ c ∧ ∀ i j, (c*(g : Matrix ι ι ℂ) i j).im = 0 := by
  rcases complex_SL_or_real_adjoint H hH (real_units_of_real_SL H hH hSL) with h | h
  · exact Or.inl h
  · exact Or.inr (fun g hg ha => RealProjectiveNormalizer.projectively_real_algebraic g (h g hg) ha)

end AmplitudeNorm.ClosedGroupComplexAlternative
