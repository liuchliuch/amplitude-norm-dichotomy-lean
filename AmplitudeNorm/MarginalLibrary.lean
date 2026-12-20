import AmplitudeNorm.DaggerLibrary
import AmplitudeNorm.DiagonalFrame
import AmplitudeNorm.ExactProbability
import AmplitudeNorm.ProductPreserverClassification

/-! # Adjoining the adjoints of a tractable library

The adjoint of a wire-permuted product uses the inverse permutation and the
reindexed adjoints of its unary factors. A common diagonal Clifford frame
also works for the adjoints, and adjoining them preserves the gate field. -/
namespace AmplitudeNorm.Marginal
open DaggerLibrary

private theorem on_dagger (G : Library) (P : ∀ {n : ℕ}, QMatrix n → Prop)
    (h : ∀ g, P (G.matrix g)) (ha : ∀ g, P (G.matrix g).conjTranspose) :
    ∀ j, P ((library G).matrix j) := by
  intro j
  change P (matrix G (decode G j))
  unfold matrix
  split
  · exact ha _
  · exact h _

private theorem product_adjoint (G : Library) (g : Fin G.gateCount)
    (h : IsProductPreserving (G.matrix g)) :
    IsProductPreserving (G.matrix g).conjTranspose := by
  obtain ⟨p, c, A, _, _, he⟩ := (isProductPreserving_iff_localUnitaryPermutation
    _ (G.left_unitary g) (G.right_unitary g)).mp h
  apply LocalProductMatrices.local_product_preserves_product _ p.symm (star c)
    (fun j => (A (p.symm j)).conjTranspose)
  intro y x
  simp only [Matrix.conjTranspose_apply, he, star_mul', star_prod]
  congr 1
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.prod_comp p (fun j => star (A (p.symm j) (x j) (y (p.symm j)))))

/-- Adjoining adjoints preserves the same tractable class in all three cases. -/
theorem dagger_easy (G : Library) (hG : G.IsEasy) : (library G).IsEasy := by
  rcases hG with h | h | ⟨D, h⟩
  · left
    refine on_dagger G (@IsMonomial) h (fun g => ?_)
    simpa only [IsMonomial, Matrix.conjTranspose_apply, ne_eq, star_eq_zero] using (h g).symm
  · exact Or.inr (Or.inl (on_dagger G (@IsProductPreserving) h
      (fun g => product_adjoint G g (h g))))
  · refine Or.inr (Or.inr ⟨D, on_dagger G (fun {_} U => IsClifford (D.conjugate U)) h ?_⟩)
    intro g
    simpa only [D.conjugate_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using (h g).conjTranspose

/-- The original gate field already contains every adjoint entry. -/
theorem dagger_field (G : Library) : (library G).fixedField = G.fixedField := by
  apply le_antisymm
  · have h := on_dagger G (fun {_} U => ∀ i j, U i j ∈ G.fixedField)
      G.matrix_mem_fixedField (fun g i j => ExactProbability.conj_mem G
        (G.matrix_mem_fixedField g j i))
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨g, i, j⟩, rfl⟩
    exact h g i j
  · have h (s : Index G) : ∀ i j, matrix G s i j ∈ (library G).fixedField := by
      obtain ⟨g, rfl⟩ := (decode G).surjective s
      exact (library G).matrix_mem_fixedField g
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨g, i, j⟩, rfl⟩
    exact h (g, false) i j

end AmplitudeNorm.Marginal
