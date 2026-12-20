import AmplitudeNorm.FullSixWireControlResumeDressing
import AmplitudeNorm.DualRailResourceCompiler

/-! Arbitrary full-rank caps give algebraic unit resources and the exact physical
extraction certificate consumed by the scalar compiler. -/
noncomputable section
namespace AmplitudeNorm.FullSixWireControlResume
open FullSixWireControl
open DualRailResource PhysicalExtraction CompilerResourceExtraction ConditionalHopping
open scoped MatrixGroups

theorem encoded_ne_zero (s : Shape) (M : Operator s) (hM : M ≠ 0) : encoded s M ≠ 0 := by
  intro hz
  have hleft : (outputEmbedding s).conjTranspose * encoded s M * inputEmbedding s = M := by
    rw [encoded_eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (outputEmbedding s).conjTranspose (outputEmbedding s),outputEmbedding_isometry,
      Matrix.one_mul,inputEmbedding_isometry,Matrix.mul_one]
  rw [hz,Matrix.mul_zero,Matrix.zero_mul] at hleft
  exact hM hleft.symm

theorem dressedRaw_ne_zero {G : Library} (s : Shape) (M : Operator s) (hM : M ≠ 0)
    (β : Gadget G 2 0) (hβ : (capMatrix β).det ≠ 0) : dressedRaw s M β ≠ 0 := by
  intro hz
  have h := dressedRaw_extraction s M β hβ
  rw [hz] at h
  have he : PhysicalExtraction.gadgetExtracted (extractor s β) (WithLp.toLp 2 (0 : Bits 6 → ℂ)) = 0 := by
    ext y x
    simp [PhysicalExtraction.gadgetExtracted,PhysicalExtraction.extracted]
  rw [he] at h
  exact encoded_ne_zero s M hM h.symm

theorem dressedRaw_algebraic {G : Library} (s : Shape) (M : Operator s)
    (hM : ∀ y x, IsAlgebraic ℚ (M y x)) (β : Gadget G 2 0) (w : Bits 6) :
    IsAlgebraic ℚ (dressedRaw s M β w) := by
  unfold dressedRaw Matrix.mulVec dotProduct
  apply CliffordAlgebraic.algebraic_sum
  intro u hu
  apply IsAlgebraic.mul _ (raw_algebraic s M hM u)
  unfold dressing productMatrix
  apply CliffordAlgebraic.algebraic_prod
  intro i hi
  dsimp only
  split_ifs
  · exact capDressing_algebraic β _ _
  · simp only [Matrix.one_apply]
    split_ifs <;> first | exact isAlgebraic_one | exact isAlgebraic_zero

def dressedTarget {G : Library} (s : Shape) (M : Operator s) (β : Gadget G 2 0) : Bits 6 → ℂ :=
  AlgebraicVectorNorm.normalized (dressedRaw s M β)

def dressedKappa {G : Library} (s : Shape) (M : Operator s) (β : Gadget G 2 0) : ℂ :=
  (‖(WithLp.toLp 2 (dressedRaw s M β) : EuclideanSpace ℂ (Bits 6))‖ : ℂ)⁻¹

theorem dressedTarget_normalized {G : Library} (s : Shape) (M : Operator s) (hM : M ≠ 0)
    (β : Gadget G 2 0) (hβ : (capMatrix β).det ≠ 0) :
    ‖(WithLp.toLp 2 (dressedTarget s M β) : EuclideanSpace ℂ (Bits 6))‖ = 1 :=
  AlgebraicVectorNorm.normalized_norm _ (dressedRaw_ne_zero s M hM β hβ)

theorem dressedTarget_algebraic {G : Library} (s : Shape) (M : Operator s)
    (hM : ∀ y x, IsAlgebraic ℚ (M y x)) (β : Gadget G 2 0) (w : Bits 6) :
    IsAlgebraic ℚ (dressedTarget s M β w) :=
  AlgebraicVectorNorm.normalized_algebraic _ (dressedRaw_algebraic s M hM β) w

theorem dressedKappa_ne_zero {G : Library} (s : Shape) (M : Operator s) (hM : M ≠ 0)
    (β : Gadget G 2 0) (hβ : (capMatrix β).det ≠ 0) : dressedKappa s M β ≠ 0 := by
  apply inv_ne_zero
  apply Complex.ofReal_ne_zero.mpr
  apply norm_ne_zero_iff.mpr
  intro h
  exact dressedRaw_ne_zero s M hM β hβ (congrArg WithLp.ofLp h)

theorem dressedKappa_algebraic {G : Library} (s : Shape) (M : Operator s)
    (hM : ∀ y x, IsAlgebraic ℚ (M y x)) (β : Gadget G 2 0) :
    IsAlgebraic ℚ (dressedKappa s M β) :=
  (AlgebraicVectorNorm.euclidean_norm_algebraic _ (dressedRaw_algebraic s M hM β)).inv

theorem dressedTarget_extraction {G : Library} (s : Shape) (M : Operator s)
    (β : Gadget G 2 0) (hβ : (capMatrix β).det ≠ 0) :
    gadgetOperator (extractor s β) (WithLp.toLp 2 (dressedTarget s M β)) =
      dressedKappa s M β • encodedOperator s M := by
  have ht : (WithLp.toLp 2 (dressedTarget s M β) : EuclideanSpace ℂ (Bits 6)) =
      dressedKappa s M β • WithLp.toLp 2 (dressedRaw s M β) := by
    ext w
    simp [dressedTarget,AlgebraicVectorNorm.normalized,dressedKappa,div_eq_mul_inv,mul_comm]
  rw [ht,gadgetOperator_smul]
  congr 1
  unfold gadgetOperator encodedOperator
  rw [dressedRaw_extraction s M β hβ]

/-- Every algebraic full-space target is available to the complex compiler.
The physical cap need only have full Schmidt rank, with arbitrary entries. -/
theorem dressed_complex_local_compiler {G : Library} {n : ℕ}
    (s : Shape) (M : Operator s) (hM : M ≠ 0) (hMa : ∀ y x, IsAlgebraic ℚ (M y x))
    (e : Option (Fin n) ≃ Bits 6)
    (S : Set (GL (Option (Fin n)) ℂ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin n)) ℂ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (hphysical : ∀ B ∈ S, ∃ T : Gadget G 6 6, ∃ ν : ℂ,
      ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧
      T.matrix * framedEmbedding e (fun _ => 1) = ν • (framedEmbedding e (fun _ => 1) * B.val))
    (β : Gadget G 2 0) (hβ : (capMatrix β).det ≠ 0) :
    LocalCompiler G s M β (dressedKappa s M β) := by
  let ψ := fun j => dressedTarget s M β (e j)
  have hemb (r : Bits 6 → ℂ) : (framedEmbedding e (fun _ => 1)).mulVec (r ∘ e) = r := by
    rw [framedEmbedding_mulVec]
    simp only [one_mul]
    funext w
    obtain ⟨j,rfl⟩ := e.surjective w
    exact basisEmbedding_on e e.injective _ j
  have he : (framedEmbedding e (fun _ => 1)).mulVec ψ = dressedTarget s M β := hemb _
  have hnorm := framedEmbedding_norm e e.injective (fun _ => 1) (by intro j; simp)
  have hu : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (Option (Fin n)))‖ = 1 := by
    have h := hnorm (WithLp.toLp 2 ψ)
    change ‖(WithLp.toLp 2 ((framedEmbedding e (fun _ => 1)).mulVec ψ) : EuclideanSpace ℂ (Bits 6))‖ = _ at h
    rw [he,dressedTarget_normalized s M hM β hβ] at h
    exact h.symm
  apply ComplexScalarResource.local_resource (framedEmbedding e (fun _ => 1)) hnorm ?_
    S halg hdense hphysical ψ (fun j => dressedTarget_algebraic s M hMa β (e j)) hu
    (extractor s β) (dressedKappa s M β) (dressedKappa_ne_zero s M hM β hβ)
    (dressedKappa_algebraic s M hMa β) (encodedOperator s M) ?_
  · intro j
    exact ⟨e j,1,one_ne_zero,isAlgebraic_one,framedEmbedding_column e (fun _ => 1) j⟩
  · rw [he]
    exact dressedTarget_extraction s M β hβ

end AmplitudeNorm.FullSixWireControlResume
