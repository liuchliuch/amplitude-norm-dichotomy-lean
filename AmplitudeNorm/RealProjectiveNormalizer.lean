import AmplitudeNorm.RealLieComplexification

/-! The normalizer of the real matrix-unit Lie directions is projectively
real. All conjugations here are mathematical coordinate calculations. -/
namespace AmplitudeNorm.RealProjectiveNormalizer
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

noncomputable def bar : Matrix ι ι ℂ →+* Matrix ι ι ℂ := (starRingEnd ℂ).mapMatrix
noncomputable def barUnit : (Matrix ι ι ℂ)ˣ →* (Matrix ι ι ℂ)ˣ := Units.map (bar (ι := ι)).toMonoidHom

@[simp] theorem bar_apply (M : Matrix ι ι ℂ) (i j : ι) : bar M i j=star (M i j) := rfl
@[simp] theorem barUnit_val (U : (Matrix ι ι ℂ)ˣ) : (barUnit U : Matrix ι ι ℂ)=bar (U : Matrix ι ι ℂ) := rfl
@[simp] theorem bar_single (i j : ι) : bar (Matrix.single i j (1 : ℂ))=Matrix.single i j 1 := by
  ext a b
  simp [bar_apply,Matrix.single_apply]

theorem bar_eq_of_real (M : Matrix ι ι ℂ) (h : ∀i j,(M i j).im=0) : bar M=M := by
  ext i j
  exact Complex.conj_eq_iff_im.mpr (h i j)

/-- If every conjugated real elementary direction is real, the conjugating
unit differs from its complex conjugate by one scalar. -/
theorem bar_scalar_of_real_adjoint (U : (Matrix ι ι ℂ)ˣ)
    (hreal : ∀i j, i ≠ j → ∀a b,
      ((((U : Matrix ι ι ℂ)*Matrix.single i j 1*(↑(U⁻¹) : Matrix ι ι ℂ)) : Matrix ι ι ℂ) a b).im=0) :
    ∃c : ℂ, bar (U : Matrix ι ι ℂ)=c • (U : Matrix ι ι ℂ) := by
  have hc : ∀i j, i ≠ j → Commute (Matrix.single i j (1 : ℂ))
      ((↑(U⁻¹) : Matrix ι ι ℂ)*(barUnit U : Matrix ι ι ℂ)) := by
    intro i j hij
    have he := bar_eq_of_real _ (hreal i j hij)
    rw [map_mul,map_mul,bar_single] at he
    change (barUnit U : Matrix ι ι ℂ)*Matrix.single i j 1*
      (↑((barUnit U)⁻¹) : Matrix ι ι ℂ) =
      (U : Matrix ι ι ℂ)*Matrix.single i j 1*(↑(U⁻¹) : Matrix ι ι ℂ) at he
    have h := congrArg (fun M : Matrix ι ι ℂ =>
      (↑(U⁻¹) : Matrix ι ι ℂ)*M*(barUnit U : Matrix ι ι ℂ)) he
    have h' : ((↑(U⁻¹) : Matrix ι ι ℂ)*(barUnit U : Matrix ι ι ℂ))*Matrix.single i j 1 =
        Matrix.single i j 1*((↑(U⁻¹) : Matrix ι ι ℂ)*(barUnit U : Matrix ι ι ℂ)) := by
      have hcancel (M : Matrix ι ι ℂ) : (↑(U⁻¹) : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ) * M) = M := by
        rw [←mul_assoc,Units.inv_mul,one_mul]
      simpa only [mul_assoc,Units.inv_mul,Units.mul_inv,mul_one,one_mul,hcancel] using h
    exact h'.symm
  obtain ⟨c,he⟩ := Matrix.mem_range_scalar_of_commute_single hc
  have he' : (↑(U⁻¹) : Matrix ι ι ℂ)*(barUnit U : Matrix ι ι ℂ) = c • (1 : Matrix ι ι ℂ) := by
    rw [←he,Matrix.scalar_apply,Matrix.smul_one_eq_diagonal]
  have hm := congrArg (fun M : Matrix ι ι ℂ => (U : Matrix ι ι ℂ)*M) he'
  refine ⟨c,?_⟩
  simpa only [←mul_assoc,Units.mul_inv,one_mul,Matrix.mul_smul,Matrix.mul_one,barUnit_val] using hm

theorem projectively_real_pivot (U : (Matrix ι ι ℂ)ˣ)
    (hreal : ∀i j, i ≠ j → ∀a b,
      ((((U : Matrix ι ι ℂ)*Matrix.single i j 1*(↑(U⁻¹) : Matrix ι ι ℂ)) : Matrix ι ι ℂ) a b).im=0) :
    ∃a b, (U : Matrix ι ι ℂ) a b ≠ 0 ∧
      ∀i j, (((U : Matrix ι ι ℂ) a b)⁻¹*(U : Matrix ι ι ℂ) i j).im=0 := by
  obtain ⟨c,hc⟩ := bar_scalar_of_real_adjoint U hreal
  obtain ⟨a,b,hab⟩ : ∃a b, (U : Matrix ι ι ℂ) a b ≠ 0 := by
    by_contra! hn
    have hU : (U : Matrix ι ι ℂ)=0 := by ext i j; exact hn i j
    exact Units.ne_zero U hU
  have hentry (i j : ι) : star ((U : Matrix ι ι ℂ) i j)=c*(U : Matrix ι ι ℂ) i j := by
    have h := congrArg (fun M : Matrix ι ι ℂ => M i j) hc
    simpa only [bar_apply,Matrix.smul_apply,smul_eq_mul] using h
  have hcn : c ≠ 0 := by
    intro hz
    have hh := hentry a b
    rw [hz,zero_mul] at hh
    exact hab (star_eq_zero.mp hh)
  refine ⟨a,b,hab,?_⟩
  intro i j
  apply Complex.conj_eq_iff_im.mp
  change (starRingEnd ℂ) (((U : Matrix ι ι ℂ) a b)⁻¹ * (U : Matrix ι ι ℂ) i j) = _
  rw [map_mul,map_inv₀]
  change (star ((U : Matrix ι ι ℂ) a b))⁻¹ * star ((U : Matrix ι ι ℂ) i j) = _
  rw [hentry a b,hentry i j]
  simp [mul_inv_rev,hcn,mul_assoc,mul_left_comm,mul_comm]

theorem projectively_real (U : (Matrix ι ι ℂ)ˣ)
    (hreal : ∀i j, i ≠ j → ∀a b,
      ((((U : Matrix ι ι ℂ)*Matrix.single i j 1*(↑(U⁻¹) : Matrix ι ι ℂ)) : Matrix ι ι ℂ) a b).im=0) :
    ∃c : ℂ, c ≠ 0 ∧ ∀i j, (c*(U : Matrix ι ι ℂ) i j).im=0 := by
  obtain ⟨a,b,hab,h⟩ := projectively_real_pivot U hreal
  exact ⟨_,inv_ne_zero hab,h⟩

/-- The real normalization can be chosen algebraic when the original entries
are algebraic. It is the inverse of one nonzero actual matrix entry. -/
theorem projectively_real_algebraic (U : (Matrix ι ι ℂ)ˣ)
    (hreal : ∀i j, i ≠ j → ∀a b,
      ((((U : Matrix ι ι ℂ)*Matrix.single i j 1*(↑(U⁻¹) : Matrix ι ι ℂ)) : Matrix ι ι ℂ) a b).im=0)
    (halg : ∀i j, IsAlgebraic ℚ ((U : Matrix ι ι ℂ) i j)) :
    ∃c : ℂ, c ≠ 0 ∧ IsAlgebraic ℚ c ∧ ∀i j, (c*(U : Matrix ι ι ℂ) i j).im=0 := by
  obtain ⟨a,b,hab,h⟩ := projectively_real_pivot U hreal
  exact ⟨_,inv_ne_zero hab,(halg a b).inv,h⟩

end AmplitudeNorm.RealProjectiveNormalizer
