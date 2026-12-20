import AmplitudeNorm.FiniteCompilerField

/-! A shared exact number field for real algebraic compiler letters and targets.
The arithmetic encoding is the existing complex-subfield encoding; every field
element is proved real, with an exact real ring embedding for geometric proofs. -/
noncomputable section
namespace AmplitudeNorm.RealCompilerField
open scoped MatrixGroups

/-- The actual intermediate field of real complex numbers. -/
def realSubfield : IntermediateField ℚ ℂ where
  carrier := {z | z.im = 0}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by intro x y hx hy; simp_all
  mul_mem' := by intro x y hx hy; simp_all [Complex.mul_im]
  inv_mem' := by intro x hx; simp_all [Complex.inv_im]
  algebraMap_mem' := by intro q; simp

structure RealDataField extends AlgebraicDataField where
  real : ∀ z : fixedField, (z : ℂ).im = 0

namespace RealDataField

def realHom (F : RealDataField) : F.fixedField →+* ℝ where
  toFun x := (x : ℂ).re
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp
  map_mul' x y := by simp [Complex.mul_re, F.real]

theorem compatible (F : RealDataField) (x : F.fixedField) :
    ((F.realHom x : ℝ) : ℂ) = (x : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [F.real]

def ofFamily {ι : Type*} [Finite ι] (z : ι → ℝ) (hz : ∀ i, IsAlgebraic ℚ (z i)) :
    RealDataField where
  toAlgebraicDataField := AlgebraicDataField.ofFamily (fun i => (z i : ℂ))
    (fun i => (hz i).algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ))
  real x := by
    have h : (AlgebraicDataField.ofFamily (fun i => (z i : ℂ))
        (fun i => (hz i).algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ))).fixedField ≤ realSubfield := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      simp [realSubfield]
    exact h x.property

theorem family_mem {ι : Type*} [Finite ι] (z : ι → ℝ) (hz : ∀ i, IsAlgebraic ℚ (z i)) (i : ι) :
    (z i : ℂ) ∈ (ofFamily z hz).fixedField :=
  AlgebraicDataField.family_mem (fun i => (z i : ℂ))
    (fun i => (hz i).algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)) i

end RealDataField

/-- A real input alphabet and target family share an exact finite arithmetic
field, with compatible complex and real matrix interpretations. -/
theorem exists_shared_field {n t u : ℕ}
    (A : Fin t → GL (Option (Fin n)) ℝ)
    (hA : ∀ i j k, IsAlgebraic ℚ ((A i).val j k))
    (seed : Fin u → Fin n → ℝ) (hs : ∀ r j, IsAlgebraic ℚ (seed r j)) :
    ∃ F : AlgebraicDataField, ∃ e : F.fixedField →+* ℝ,
      (∀ x, ((e x : ℝ) : ℂ) = (x : ℂ)) ∧
      ∃ AF : Fin t → GL (Option (Fin n)) F.fixedField,
      ∃ SF : Fin u → Fin n → F.fixedField,
        (∀ i, Matrix.GeneralLinearGroup.map e (AF i) = A i) ∧
        (∀ r j, e (SF r j) = seed r j) := by
  let z : (Fin t × Option (Fin n) × Option (Fin n)) ⊕ (Fin u × Fin n) → ℝ :=
    Sum.elim (fun i => (A i.1).val i.2.1 i.2.2) (fun i => seed i.1 i.2)
  have hz : ∀ i, IsAlgebraic ℚ (z i) := by
    intro i
    cases i with
    | inl i => exact hA _ _ _
    | inr i => exact hs _ _
  let F := RealDataField.ofFamily z hz
  have hm : ∀ i j k, (((A i).val j k : ℝ) : ℂ) ∈ F.fixedField := fun i j k =>
    RealDataField.family_mem z hz (.inl (i,j,k))
  have hseed : ∀ r j, (seed r j : ℂ) ∈ F.fixedField := fun r j =>
    RealDataField.family_mem z hz (.inr (r,j))
  let AC := fun i => Matrix.GeneralLinearGroup.map Complex.ofRealHom (A i)
  let AF := fun i => FiniteCompilerField.liftGL F.toAlgebraicDataField (AC i) (hm i)
  refine ⟨F.toAlgebraicDataField, F.realHom, F.compatible, AF,
    fun r j => ⟨(seed r j : ℂ), hseed r j⟩, ?_, ?_⟩
  · intro i
    apply Matrix.GeneralLinearGroup.ext
    intro j k
    change (((A i).val j k : ℝ) : ℂ).re = (A i).val j k
    rfl
  · intro r j
    rfl

/-- The complex Euclidean norm used by the rational distance machine equals
that of its exact real embedding on every arithmetic state. -/
theorem tail_norm_eq {n : ℕ} (F : AlgebraicDataField) (e : F.fixedField →+* ℝ)
    (he : ∀ x, ((e x : ℝ) : ℂ) = (x : ℂ)) (x : Fin n → F.fixedField) :
    ‖BackwardWordAlgorithm.tail F x‖ =
      ‖(WithLp.toLp 2 (fun i => e (x i)) : EuclideanSpace ℝ (Fin n))‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i hi
  change ‖(x i : ℂ)‖^2 = ‖e (x i)‖^2
  rw [← he]
  simp

def realize {n : ℕ} {F : AlgebraicDataField} (e : F.fixedField →+* ℝ)
    (x : Fin n → F.fixedField) : Fin n → ℝ := fun i => e (x i)

def realTail {n : ℕ} {F : AlgebraicDataField} (e : F.fixedField →+* ℝ)
    (x : Fin n → F.fixedField) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (realize e x)

def realMatrix {n : ℕ} {F : AlgebraicDataField} (e : F.fixedField →+* ℝ)
    (A : GL (Option (Fin n)) F.fixedField) : GL (Option (Fin n)) ℝ :=
  Matrix.GeneralLinearGroup.map e A

theorem denominator_realize {n : ℕ} {F : AlgebraicDataField} (e : F.fixedField →+* ℝ)
    (A : GL (Option (Fin n)) F.fixedField) (x : Fin n → F.fixedField) :
    ProjectiveWords.denominator (realMatrix e A).val (realize e x) =
      e (ProjectiveWords.denominator A.val x) := by
  simp [ProjectiveWords.denominator, ProjectiveWords.chart, Matrix.mulVec, dotProduct,
    realMatrix, Matrix.GeneralLinearGroup.map, realize, Fintype.sum_option]

theorem action_realize {n : ℕ} {F : AlgebraicDataField} (e : F.fixedField →+* ℝ)
    (A : GL (Option (Fin n)) F.fixedField) (x : Fin n → F.fixedField) :
    ProjectiveWords.action (realMatrix e A).val (realize e x) =
      realize e (ProjectiveWords.action A.val x) := by
  funext i
  simp [ProjectiveWords.action, ProjectiveWords.denominator, ProjectiveWords.chart,
    Matrix.mulVec, dotProduct, realMatrix, Matrix.GeneralLinearGroup.map, realize,
    Fintype.sum_option]

theorem realTail_norm {n : ℕ} (F : AlgebraicDataField) (e : F.fixedField →+* ℝ)
    (he : ∀ x, ((e x : ℝ) : ℂ) = (x : ℂ)) (x : Fin n → F.fixedField) :
    ‖realTail e x‖ = ‖BackwardWordAlgorithm.tail F x‖ := (tail_norm_eq F e he x).symm

theorem realTail_sub {n : ℕ} {F : AlgebraicDataField} (e : F.fixedField →+* ℝ)
    (x y : Fin n → F.fixedField) : realTail e (x-y) = realTail e x - realTail e y := by
  ext i
  exact map_sub e _ _

theorem realTail_action {n : ℕ} {F : AlgebraicDataField} (e : F.fixedField →+* ℝ)
    (A : GL (Option (Fin n)) F.fixedField) (x : Fin n → F.fixedField) :
    realTail e (ProjectiveWords.action A.val x) =
      WithLp.toLp 2 (ProjectiveWords.action (realMatrix e A).val (realTail e x).ofLp) := by
  exact congrArg (WithLp.toLp 2) (action_realize e A x).symm

end AmplitudeNorm.RealCompilerField
