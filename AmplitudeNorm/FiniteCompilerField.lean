import AmplitudeNorm.BackwardWordAlgorithm

/-! Finite algebraic compiler alphabets and finitely many targets share one
fixed number field. This is arithmetic bookkeeping, not a physical gate extension. -/
noncomputable section
namespace AmplitudeNorm.FiniteCompilerField
open scoped MatrixGroups
open BackwardWordAlgorithm

/-- Invertibility descends to any intermediate field containing all entries. -/
def liftGL {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : AlgebraicDataField) (A : GL ι ℂ)
    (h : ∀ i j, A.val i j ∈ F.fixedField) : GL ι F.fixedField := by
  let M : Matrix ι ι F.fixedField := fun i j => ⟨A.val i j, h i j⟩
  apply Matrix.GeneralLinearGroup.mkOfDetNeZero M
  intro hz
  apply A.det_ne_zero
  have he := F.fixedField.subtype.map_det M
  rw [hz, map_zero] at he
  exact he.symm

@[simp] theorem liftGL_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : AlgebraicDataField) (A : GL ι ℂ)
    (h : ∀ i j, A.val i j ∈ F.fixedField) :
    Matrix.GeneralLinearGroup.map F.fixedField.subtype (liftGL F A h) = A := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rfl

/-- Exact finite-field realization of all letters and target coordinates.
Inverses are not extra generators: their entries lie in the same field. -/
theorem exists_shared_field {n t u : ℕ}
    (A : Fin t → GL (Option (Fin n)) ℂ)
    (hA : ∀ i j k, IsAlgebraic ℚ ((A i).val j k))
    (seed : Fin u → Fin n → ℂ) (hs : ∀ r j, IsAlgebraic ℚ (seed r j)) :
    ∃ F : AlgebraicDataField,
      ∃ AF : Fin t → GL (Option (Fin n)) F.fixedField,
      ∃ SF : Fin u → Fin n → F.fixedField,
        (∀ i, complexMatrix F (AF i) = A i) ∧
        (∀ r, realize F (SF r) = seed r) := by
  let z : (Fin t × Option (Fin n) × Option (Fin n)) ⊕ (Fin u × Fin n) → ℂ :=
    Sum.elim (fun i => (A i.1).val i.2.1 i.2.2) (fun i => seed i.1 i.2)
  have hz : ∀ i, IsAlgebraic ℚ (z i) := by
    intro i
    cases i with
    | inl i => exact hA _ _ _
    | inr i => exact hs _ _
  let F := AlgebraicDataField.ofFamily z hz
  have hm : ∀ i j k, (A i).val j k ∈ F.fixedField := fun i j k =>
    AlgebraicDataField.family_mem z hz (.inl (i,j,k))
  have hseed : ∀ r j, seed r j ∈ F.fixedField := fun r j =>
    AlgebraicDataField.family_mem z hz (.inr (r,j))
  refine ⟨F, fun i => liftGL F (A i) (hm i), fun r j => ⟨seed r j, hseed r j⟩, ?_, ?_⟩
  · intro i
    exact liftGL_map F (A i) (hm i)
  · intro r
    rfl

end AmplitudeNorm.FiniteCompilerField
