import AmplitudeNorm.CoherentUnaryLieRecoveryProjectiveCompactness
import AmplitudeNorm.CoherentControlThreeRays

/-! A nonconstant reversible pencil cannot act through finitely many images of
three distinct rays. This is the finite-orbit obstruction before the remaining
one/two-ray (monomial-frame) cases. Charts are used only as set-theoretic labels. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume

def vectorChart (v : Fin 2 → ℂ) : Option ℂ := ProjectiveGrid.chart (v 0,v 1)

/-- Three-ray scalar rigidity in the same coordinate chart as the physical Lie. -/
theorem scalar_of_three_fixed_vectors (M : UnaryMatrix) (v : Fin 3 → Fin 2 → ℂ)
    (hn : ∀ i, v i ≠ 0)
    (hd : Pairwise (fun i j => v i 0 * v j 1 ≠ v j 0 * v i 1))
    (hfix : ∀ i, (M *ᵥ v i) 0 * v i 1 = v i 0 * (M *ᵥ v i) 1) :
    ∃ c : ℂ, M = c • 1 := by
  let A : Matrix Bool Bool ℂ := fun a b => M (finTwoEquiv.symm a) (finTwoEquiv.symm b)
  have hnonzero (i : Fin 3) : ProjectiveGrid.NonzeroRay (v i 0,v i 1) := by
    by_contra hh
    simp only [ProjectiveGrid.NonzeroRay, not_or, not_not] at hh
    apply hn i
    ext j; fin_cases j <;> simp [hh.1,hh.2]
  obtain ⟨c,hc⟩ := CoherentControl.matrix_scalar_of_three_fixed_rays A
    (fun i => (v i 0,v i 1)) hnonzero hd
    (by intro i; simpa [A,finTwoEquiv,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using hfix i)
  refine ⟨c,?_⟩
  ext i j
  have he := congrArg (fun N : Matrix Bool Bool ℂ => N (finTwoEquiv i) (finTwoEquiv j)) hc
  simpa [A,Matrix.one_apply] using he

/-- Three equal projective images identify invertible matrices up to scalar. -/
theorem proportional_of_three_vector_images (M N : UnaryMatrixˣ)
    (v : Fin 3 → Fin 2 → ℂ) (hn : ∀ i, v i ≠ 0)
    (hd : Pairwise (fun i j => v i 0 * v j 1 ≠ v j 0 * v i 1))
    (he : ∀ i, vectorChart ((M : UnaryMatrix) *ᵥ v i) =
      vectorChart ((N : UnaryMatrix) *ᵥ v i)) :
    ∃ c : ℂ, (M : UnaryMatrix) = c • (N : UnaryMatrix) := by
  have hfix (i : Fin 3) :
      (((↑(N⁻¹) : UnaryMatrix) * (M : UnaryMatrix)) *ᵥ v i) 0 * v i 1 =
      v i 0 * (((↑(N⁻¹) : UnaryMatrix) * (M : UnaryMatrix)) *ᵥ v i) 1 := by
    have hw : ((M : UnaryMatrix) *ᵥ v i) 0 * ((N : UnaryMatrix) *ᵥ v i) 1 =
        ((N : UnaryMatrix) *ᵥ v i) 0 * ((M : UnaryMatrix) *ᵥ v i) 1 := by
      by_contra h
      exact ProjectiveGrid.chart_ne_of_distinct
        (((M : UnaryMatrix) *ᵥ v i) 0, ((M : UnaryMatrix) *ᵥ v i) 1)
        (((N : UnaryMatrix) *ᵥ v i) 0, ((N : UnaryMatrix) *ᵥ v i) 1) h (he i)
    have hh := wedge_mulVec (↑(N⁻¹) : UnaryMatrix) ((M : UnaryMatrix) *ᵥ v i)
      ((N : UnaryMatrix) *ᵥ v i)
    rw [sub_eq_zero.mpr hw,mul_zero] at hh
    simpa only [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec] using sub_eq_zero.mp hh
  obtain ⟨c,hc⟩ := scalar_of_three_fixed_vectors ((↑(N⁻¹) : UnaryMatrix) * (M : UnaryMatrix)) v hn hd hfix
  have hh := congrArg (fun X : UnaryMatrix => (N : UnaryMatrix) * X) hc
  refine ⟨c,?_⟩
  simpa only [← mul_assoc,Units.mul_inv,one_mul,Matrix.mul_smul,mul_one] using hh

/-- On an infinite parameter set, a nonconstant invertible pencil cannot give
only finitely many possible images of three distinct rays. -/
theorem infinite_pencil_no_finite_three_images (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hnonconstant : ¬ ∃ c : ℂ, B = c • (A : UnaryMatrix))
    (T : Set ℂ) (hT : T.Infinite) (u : T → UnaryMatrixˣ)
    (hu : ∀ z : T, (u z : UnaryMatrix) = (A : UnaryMatrix) + (z : ℂ) • B)
    (v : Fin 3 → Fin 2 → ℂ) (hn : ∀ i, v i ≠ 0)
    (hd : Pairwise (fun i j => v i 0 * v j 1 ≠ v j 0 * v i 1))
    (F : Set (Option ℂ)) (hF : F.Finite)
    (himages : ∀ z : T, ∀ i, vectorChart ((u z : UnaryMatrix) *ᵥ v i) ∈ F) : False := by
  classical
  letI : Infinite T := hT.to_subtype
  letI : Finite F := hF.to_subtype
  let f : T → Fin 3 → F := fun z i => ⟨vectorChart ((u z : UnaryMatrix) *ᵥ v i), himages z i⟩
  have hf : Function.Injective f := by
    intro z w he
    have him (i : Fin 3) : vectorChart ((u z : UnaryMatrix) *ᵥ v i) =
        vectorChart ((u w : UnaryMatrix) *ᵥ v i) := congrArg Subtype.val (congrFun he i)
    obtain ⟨c,hc⟩ := proportional_of_three_vector_images (u z) (u w) v hn hd him
    rw [hu z,hu w] at hc
    exact Subtype.ext (pencil_projectively_injective A B hnonconstant hc)
  letI : Finite T := Finite.of_injective f hf
  exact Infinite.false (inferInstance : Infinite T)

end AmplitudeNorm.CoherentUnaryLieRecovery
