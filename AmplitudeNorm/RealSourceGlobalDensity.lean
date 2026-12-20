import AmplitudeNorm.LocalRealSourceDensity

namespace AmplitudeNorm.RealSourceGlobalDensity
open Matrix RealProjectiveSource ActualSectorCompilerSource LocalRealSourceDensity
open Filter Topology
open scoped Matrix.Norms.L2Operator MatrixGroups
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem transvection_pow {i j : ι} (hij : i ≠ j) (t : ℝ) (n : ℕ) :
    (SpecialLinearGroup.transvection hij t)^n = SpecialLinearGroup.transvection hij ((n:ℝ)*t) := by
  induction n with
  | zero => apply Subtype.ext; simp [SpecialLinearGroup.transvection_coe]
  | succ n ih =>
    rw [pow_succ,ih,← SpecialLinearGroup.transvection_add]
    congr 1
    push_cast
    ring

theorem continuous_complex_transvection {i j : ι} (hij : i ≠ j) :
    Continuous (fun t : ℝ => (SpecialLinearGroup.transvection hij t : Matrix ι ι ℝ).map Complex.ofReal) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  simp only [Matrix.map_apply,SpecialLinearGroup.transvection_coe,Matrix.add_apply,
    Matrix.single_apply,Matrix.one_apply]
  split_ifs <;> fun_prop

/-- Local real source approximation generates all real special-linear targets
by finite positive powers of small transvections. -/
theorem full_projective_density (A : Submonoid (Matrix ι ι ℂ))
    (hA : ∀ M ∈ A, ∀ i j, IsAlgebraic ℚ (M i j))
    (V : Set (Matrix ι ι ℂ)) (hV : IsOpen V) (h1 : (1 : Matrix ι ι ℂ) ∈ V)
    (hreal : ∀ M ∈ V, M ∈ scalarSaturation (A : Set (Matrix ι ι ℂ)) →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, (c*M i j).im = 0)
    (hclosure : ∀ Q : SpecialLinearGroup ι ℝ,
      (Q : Matrix ι ι ℝ).map Complex.ofReal ∈
        closure (scalarSaturation (A : Set (Matrix ι ι ℂ)))) :
    ∀ Q : SpecialLinearGroup ι ℝ, Q.toPGL ∈
      closure (ProjGenLinGroup.mk '' (realUnits A : Set (GL ι ℝ))) := by
  letI : IsTopologicalGroup PGL(ι,ℝ) :=
    inferInstanceAs (IsTopologicalGroup (GL ι ℝ ⧸ Subgroup.center (GL ι ℝ)))
  let C : Submonoid (PGL(ι,ℝ)) := ((realUnits A).map ProjGenLinGroup.mk).topologicalClosure
  change ∀ Q : SpecialLinearGroup ι ℝ, Q.toPGL ∈ C
  apply SpecialLinearGeneration.transvection_induction
  · intro i j hij t
    have ht : Tendsto (fun n : ℕ =>
        (SpecialLinearGroup.transvection hij (t/(n:ℝ)) : Matrix ι ι ℝ).map Complex.ofReal)
        atTop (𝓝 (1 : Matrix ι ι ℂ)) := by
      have h := (continuous_complex_transvection hij).continuousAt.tendsto.comp
        (tendsto_const_div_atTop_nhds_zero_nat t)
      simpa [SpecialLinearGroup.transvection_coe,Function.comp_def] using h
    have hev : ∀ᶠ n : ℕ in atTop,
        (SpecialLinearGroup.transvection hij (t/(n:ℝ)) : Matrix ι ι ℝ).map Complex.ofReal ∈ V :=
      ht (hV.mem_nhds h1)
    obtain ⟨n,hnV,hn⟩ := (hev.and (eventually_ge_atTop 1)).exists
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hsmall : (SpecialLinearGroup.transvection hij (t/(n:ℝ))).toPGL ∈ C := by
      apply local_projective_density A hA V hV hreal
        (SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij (t/(n:ℝ)))) hnV
        (hclosure _) i
      simp [SpecialLinearGroup.transvection_coe,Matrix.single_apply,hij,hij.symm]
    have hpow := C.pow_mem hsmall n
    rw [← map_pow,transvection_pow] at hpow
    have he : (n:ℝ)*(t/(n:ℝ)) = t := by field_simp
    simpa only [he] using hpow
  · intro Q R hQ hR
    simpa only [map_mul] using C.mul_mem hQ hR

end AmplitudeNorm.RealSourceGlobalDensity
