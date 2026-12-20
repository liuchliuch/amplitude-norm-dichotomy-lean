import AmplitudeNorm.RealComplexControlIntegration

/-! Real Lie algebras containing all real matrix units: one nonscalar
imaginary direction forces all complex special-linear directions. -/
namespace AmplitudeNorm.RealLieComplexification
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def diagonalDifference (i j : ι) : Matrix ι ι ℂ :=
  Matrix.single i i 1 - Matrix.single j j 1

noncomputable def isolate (H M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1/24 : ℝ) • (⁅H,⁅H,⁅H,⁅H,M⁆⁆⁆⁆ + (2 : ℝ) • ⁅H,⁅H,⁅H,M⁆⁆⁆ -
    ⁅H,⁅H,M⁆⁆ - (2 : ℝ) • ⁅H,M⁆)

theorem diagonalDifference_lie (i j u v : ι) (M : Matrix ι ι ℂ) :
    ⁅diagonalDifference i j,M⁆ u v =
      ((if i=u then (1 : ℂ) else 0)-(if j=u then 1 else 0)-
       ((if i=v then 1 else 0)-(if j=v then 1 else 0)))*M u v := by
  change (((Matrix.single i i (1:ℂ)-Matrix.single j j 1)*M-
    M*(Matrix.single i i 1-Matrix.single j j 1)) : Matrix ι ι ℂ) u v = _
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_apply]
  split_ifs <;> simp_all [Matrix.mul_apply,Matrix.single_apply] <;> ring

/-- A real polynomial in ad(Eii-Ejj) isolates the +2 eigenspace, exactly one
matrix entry. No complex scalar closure is assumed. -/
theorem isolate_single (i j : ι) (hij : i ≠ j) (M : Matrix ι ι ℂ) :
    isolate (diagonalDifference i j) M = Matrix.single i j (M i j) := by
  ext u v
  simp only [isolate,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
    diagonalDifference_lie,Complex.real_smul,Matrix.single_apply]
  by_cases hiu : i=u <;> by_cases hju : j=u <;> by_cases hiv : i=v <;> by_cases hjv : j=v <;>
    simp_all <;> ring

theorem diagonalDifference_mem (L : LieSubalgebra ℝ (Matrix ι ι ℂ))
    (hE : ∀ i j, i ≠ j → Matrix.single i j (1 : ℂ) ∈ L) (i j : ι) :
    diagonalDifference i j ∈ L := by
  by_cases hij : i=j
  · subst j; simp [diagonalDifference]
  · have h := L.lie_mem (hE i j hij) (hE j i (Ne.symm hij))
    rw [MatrixUnitControl.bracket_single_reverse] at h
    exact h

theorem single_entry_mem (L : LieSubalgebra ℝ (Matrix ι ι ℂ))
    (hE : ∀ i j, i ≠ j → Matrix.single i j (1 : ℂ) ∈ L)
    {M : Matrix ι ι ℂ} (hM : M ∈ L) (i j : ι) (hij : i ≠ j) :
    Matrix.single i j (M i j) ∈ L := by
  rw [←isolate_single i j hij M]
  have hH := diagonalDifference_mem L hE i j
  have h1 := L.lie_mem hH hM
  have h2 := L.lie_mem hH h1
  have h3 := L.lie_mem hH h2
  have h4 := L.lie_mem hH h3
  exact L.smul_mem _ (L.sub_mem (L.sub_mem (L.add_mem h4 (L.smul_mem _ h3)) h2) (L.smul_mem _ h1))

theorem imaginary_unit_of_entry (L : LieSubalgebra ℝ (Matrix ι ι ℂ))
    (hE : ∀ i j, i ≠ j → Matrix.single i j (1 : ℂ) ∈ L)
    {M : Matrix ι ι ℂ} (hM : M ∈ L) (i j : ι) (hij : i ≠ j) (him : (M i j).im ≠ 0) :
    Matrix.single i j Complex.I ∈ L := by
  have hs := L.sub_mem (single_entry_mem L hE hM i j hij) (L.smul_mem (M i j).re (hE i j hij))
  have h := L.smul_mem ((M i j).im)⁻¹ hs
  have he : ((M i j).im)⁻¹ • (Matrix.single i j (M i j) -
      (M i j).re • Matrix.single i j (1 : ℂ)) = Matrix.single i j Complex.I := by
    have hc : ((M i j).im)⁻¹ • (M i j-(M i j).re • (1 : ℂ)) = Complex.I := by
      rw [Complex.real_smul,Complex.real_smul]
      have hpos : ((M i j).im : ℂ) ≠ 0 := by exact_mod_cast him
      rw [Complex.ofReal_inv]
      apply (mul_left_cancel₀ hpos)
      rw [mul_inv_cancel_left₀ hpos]
      have hz := Complex.re_add_im (M i j)
      linear_combination -hz
    ext u v
    simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.single_apply]
    split_ifs <;> simp_all
  rwa [he] at h


theorem bracket_chain (i j k : ι) (hik : i ≠ k) (a b : ℂ) :
    ⁅Matrix.single i j a, Matrix.single j k b⁆ = Matrix.single i k (a*b) := by
  change Matrix.single i j a * Matrix.single j k b - Matrix.single j k b * Matrix.single i j a = _
  simp [Matrix.single_mul_single_of_ne,hik.symm]

theorem all_imaginary_units (L : LieSubalgebra ℝ (Matrix ι ι ℂ))
    (hE : ∀ i j, i ≠ j → Matrix.single i j (1 : ℂ) ∈ L)
    (i j : ι) (hij : i ≠ j) (hI : Matrix.single i j Complex.I ∈ L) :
    ∀ a b, a ≠ b → Matrix.single a b Complex.I ∈ L := by
  have hrev : Matrix.single j i Complex.I ∈ L := by
    have h := L.smul_mem (1/2 : ℝ) (L.lie_mem (hE j i (Ne.symm hij)) (L.lie_mem hI (hE j i (Ne.symm hij))))
    have he : (1/2 : ℝ) • ⁅Matrix.single j i (1 : ℂ),
        ⁅Matrix.single i j Complex.I, Matrix.single j i 1⁆⁆ = Matrix.single j i Complex.I := by
      change (1/2 : ℝ) • (Matrix.single j i (1 : ℂ)*(Matrix.single i j Complex.I*Matrix.single j i 1-
        Matrix.single j i 1*Matrix.single i j Complex.I) -
        (Matrix.single i j Complex.I*Matrix.single j i 1-Matrix.single j i 1*Matrix.single i j Complex.I)*Matrix.single j i 1) = _
      simp [Matrix.mul_sub,Matrix.sub_mul,Matrix.single_mul_single_of_ne,hij,(Ne.symm hij),
        ←Matrix.single_add,Matrix.smul_single,Complex.real_smul]
      congr 1
      ring
    rwa [he] at h
  have row (k : ι) (hik : i ≠ k) : Matrix.single i k Complex.I ∈ L := by
    by_cases hjk : j=k
    · subst k; exact hI
    · have h := L.lie_mem hI (hE j k hjk)
      simpa [bracket_chain i j k hik] using h
  have col (k : ι) (hki : k ≠ i) : Matrix.single k i Complex.I ∈ L := by
    by_cases hkj : k=j
    · subst k; exact hrev
    · have h := L.lie_mem (hE k j hkj) hrev
      simpa [bracket_chain k j i hki] using h
  intro a b hab
  by_cases hai : a=i
  · subst a; exact row b hab
  by_cases hbi : b=i
  · subst b; exact col a hab
  have h := L.lie_mem (col a hai) (hE i b (Ne.symm hbi))
  simpa [bracket_chain a i b hab] using h

/-- A traceless nonreal generator cannot have only a common imaginary diagonal.
One off-diagonal imaginary unit can therefore always be extracted. -/
theorem imaginary_seed (L : LieSubalgebra ℝ (Matrix ι ι ℂ))
    (hE : ∀ i j, i ≠ j → Matrix.single i j (1 : ℂ) ∈ L)
    {M : Matrix ι ι ℂ} (hM : M ∈ L) (htr : Matrix.trace M=0)
    (hn : ∃ i j, (M i j).im ≠ 0) :
    ∃ i j, i ≠ j ∧ Matrix.single i j Complex.I ∈ L := by
  obtain ⟨i,j,hijim⟩ := hn
  by_cases hij : i=j
  · subst j
    have ht : ∑ k, (M k k).im=0 := by
      simpa [Matrix.trace,Matrix.diag] using congrArg Complex.im htr
    have hex : ∃ j, (M j j).im ≠ (M i i).im := by
      by_contra! hh
      have hs : ∑ k, (M k k).im=(Fintype.card ι : ℝ)*(M i i).im := by simp [hh]
      have hc : (0 : ℝ)<Fintype.card ι := by
        have : Nonempty ι := ⟨i⟩
        exact_mod_cast Fintype.card_pos
      rw [hs] at ht
      exact hijim ((mul_eq_zero.mp ht).resolve_left (ne_of_gt hc))
    obtain ⟨j,hj⟩ := hex
    have hij : i ≠ j := by intro h; subst j; exact hj rfl
    let N := ⁅Matrix.single i j (1 : ℂ),M⁆
    have hN : N ∈ L := L.lie_mem (hE i j hij) hM
    have he : N i j=M j j-M i i := by
      change ((Matrix.single i j (1 : ℂ)*M-M*Matrix.single i j 1) : Matrix ι ι ℂ) i j = _
      simp
    refine ⟨i,j,hij,imaginary_unit_of_entry L hE hN i j hij ?_⟩
    rw [he,Complex.sub_im]
    exact sub_ne_zero.mpr hj
  · exact ⟨i,j,hij,imaginary_unit_of_entry L hE hM i j hij hijim⟩

theorem complexification (L : LieSubalgebra ℝ (Matrix ι ι ℂ))
    (hE : ∀ i j, i ≠ j → Matrix.single i j (1 : ℂ) ∈ L)
    {M : Matrix ι ι ℂ} (hM : M ∈ L) (htr : Matrix.trace M=0)
    (hn : ∃ i j, (M i j).im ≠ 0) : ∀ i j, i ≠ j → Matrix.single i j Complex.I ∈ L := by
  obtain ⟨i,j,hij,hI⟩ := imaginary_seed L hE hM htr hn
  exact all_imaginary_units L hE i j hij hI

end AmplitudeNorm.RealLieComplexification
