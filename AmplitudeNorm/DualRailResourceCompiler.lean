import AmplitudeNorm.DualRailResourceSector
import AmplitudeNorm.ResourcePrimitives
import AmplitudeNorm.ComplexScalarResource
import AmplitudeNorm.RealScalarResource

/-! The actual odd-cap certificate fed into the existing scalar-controlled
local-resource compilers, for both real and complex control alternatives. -/
noncomputable section
namespace AmplitudeNorm.DualRailResource
open scoped MatrixGroups
open PhysicalCompilerWord CompilerResourceExtraction PhysicalExtraction

/-- Algebraic diagonal coordinates on an injectively indexed computational sector. -/
def framedEmbedding {α : Type*} (e : α → Bits 6) (φ : α → ℂ) : Matrix (Bits 6) α ℂ :=
  fun w j => basisEmbedding e w j * φ j

theorem framedEmbedding_mulVec {α : Type*} [Fintype α]
    (e : α → Bits 6) (φ v : α → ℂ) :
    (framedEmbedding e φ).mulVec v = (basisEmbedding e).mulVec (fun j => φ j * v j) := by
  ext w
  simp only [framedEmbedding, Matrix.mulVec, dotProduct, mul_assoc]

theorem framedEmbedding_norm {α : Type*} [Fintype α] [DecidableEq α]
    (e : α → Bits 6) (he : Function.Injective e) (φ : α → ℂ)
    (hφ : ∀ j, ‖φ j‖ = 1) (v : EuclideanSpace ℂ α) :
    ‖Matrix.toEuclideanLin (framedEmbedding e φ) v‖ = ‖v‖ := by
  change ‖(WithLp.toLp 2 ((framedEmbedding e φ).mulVec v) : EuclideanSpace ℂ (Bits 6))‖ = ‖v‖
  rw [framedEmbedding_mulVec]
  have hn := basisEmbedding_norm e he
    (WithLp.toLp 2 (fun j => φ j * v j) : EuclideanSpace ℂ α)
  change ‖(WithLp.toLp 2 ((basisEmbedding e).mulVec (fun j => φ j * v j)) :
    EuclideanSpace ℂ (Bits 6))‖ = _ at hn
  rw [hn]
  have hs : ‖(WithLp.toLp 2 (fun j => φ j * v j) : EuclideanSpace ℂ α)‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, norm_mul, hφ, one_mul]
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun j => φ j * v j) : EuclideanSpace ℂ α), norm_nonneg v]

theorem framedEmbedding_column {α : Type*} [Fintype α] [DecidableEq α]
    (e : α → Bits 6) (φ : α → ℂ) (j : α) :
    (framedEmbedding e φ).mulVec (Pi.single j 1) = φ j • Pi.single (e j) 1 := by
  classical
  ext w
  simp [framedEmbedding, basisEmbedding, Matrix.mulVec, dotProduct, Pi.single_apply,
    eq_comm, ite_mul]

theorem framedEmbedding_target {α : Type*} [Fintype α]
    (e : α → Bits 6) (he : Function.Injective e) (φ : α → ℂ)
    (s : Shape) (M : Operator s)
    (hsupport : ∀ w, target s M w ≠ 0 → w ∈ Set.range e)
    (hφtarget : ∀ j, target s M (e j) ≠ 0 → φ j = 1) :
    (framedEmbedding e φ).mulVec (indexedTarget e s M) = target s M := by
  rw [framedEmbedding_mulVec]
  have heq : (fun j => φ j * indexedTarget e s M j) = indexedTarget e s M := by
    funext j
    by_cases h : target s M (e j) = 0
    · simp [indexedTarget,h]
    · simp [indexedTarget,hφtarget j h]
  rw [heq, indexedTarget_embedding e he s M hsupport]

/-- The full constructive conclusion, keeping the same scalar across error,
logarithmic magnitude, exact field evaluation, and relative approximation. -/
def LocalCompiler (G : Library) (s : Shape) (M : Operator s)
    (β : Gadget G 2 0) (κ : ℂ) : Prop :=
    ∃ R : ℚ, 0 < R ∧ ∃ t : ℕ, ∃ letters : Fin t → Gadget G 6 6,
    ∃ x : Bits 6, ∃ f : ℕ → List ℕ,
    ∃ approx : List ℕ × ℕ → ℚ, ∃ F : AlgebraicDataField,
    ∃ eval : List ℕ → F.fixedField, ∃ logBound : ℝ, 0 ≤ logBound ∧
      PlanarHom.Complexity.FP PlanarHom.Complexity.BitEncoding.unaryNat
        PlanarHom.Complexity.BitEncoding.nat.list f ∧
      PlanarHom.Complexity.FP
        (PlanarHom.Complexity.BitEncoding.nat.list.prod PlanarHom.Complexity.BitEncoding.unaryNat)
        PlanarHom.Complexity.BitEncoding.rat approx ∧
      PlanarHom.Complexity.FP PlanarHom.Complexity.BitEncoding.nat.list F.fieldEncoding eval ∧
      (∀ d, ∃ w : List (Fin t), ∃ lam : ℂ,
        f d = w.map Fin.val ∧ w.length = d ∧ lam ≠ 0 ∧ IsAlgebraic ℚ lam ∧
        ‖lam⁻¹ • attachedOperator ((compile letters w).pinInput x) (extractor s β) - encodedOperator s M‖ ≤
          ‖κ‖⁻¹ * ((R : ℝ) * (1 / 3 : ℝ)^d) ∧
        |Real.log ‖lam‖| ≤ logBound * (d+1) ∧
        ((eval (f d) : F.fixedField) : ℂ) = lam ∧
        ∀ p, |(approx (f d,p) : ℝ) - ‖lam‖| ≤ ‖lam‖ / (2 : ℝ)^p)

/-- Complex control plus an actual odd cap yields the constructive local simulation;
no resource normalization or extraction identity is an input hypothesis. -/
theorem complex_local_compiler {G : Library} {n : ℕ}
    (s : Shape) (M : Operator s) (hM : M ≠ 0)
    (hMa : ∀ y x, IsAlgebraic ℚ (M y x))
    (e : Option (Fin n) → Bits 6) (he : Function.Injective e)
    (hsupport : ∀ w, target s M w ≠ 0 → w ∈ Set.range e)
    (φ : Option (Fin n) → ℂ) (hφ : ∀ j, ‖φ j‖ = 1)
    (hφa : ∀ j, IsAlgebraic ℚ (φ j))
    (hφtarget : ∀ j, target s M (e j) ≠ 0 → φ j = 1)
    (S : Set (GL (Option (Fin n)) ℂ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin n)) ℂ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (hphysical : ∀ B ∈ S, ∃ T : Gadget G 6 6, ∃ ν : ℂ,
      ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧
        T.matrix * framedEmbedding e φ = ν • (framedEmbedding e φ * B.val))
    (β : Gadget G 2 0) (c d : ℂ) (hβ : IsOddCap β c d) (hcd : c*d ≠ 0) :
    LocalCompiler G s M β (kappa s M c d) := by
  have hφnz : ∀ j, φ j ≠ 0 := by
    intro j hj
    have h := hφ j
    simp [hj] at h
  obtain ⟨hc,hd⟩ := oddCap_algebraic β c d hβ
  apply ComplexScalarResource.local_resource (framedEmbedding e φ)
    (framedEmbedding_norm e he φ hφ) ?_ S halg hdense hphysical
    (indexedTarget e s M) (fun j => target_algebraic s M hMa (e j))
    (indexedTarget_normalized e he s M hM hsupport)
    (extractor s β) (kappa s M c d) (kappa_ne_zero s M hM c d hcd)
    (kappa_algebraic s M hMa c d hc hd) (encodedOperator s M) ?_
  · intro j
    exact ⟨e j, φ j, hφnz j, hφa j, framedEmbedding_column e φ j⟩
  · rw [framedEmbedding_target e he φ s M hsupport hφtarget]
    exact extraction_operator s M β c d hβ

def realIndexedTarget {α : Type*} (e : α → Bits 6) (s : Shape) (M : Operator s) : α → ℝ :=
  fun j => (target s M (e j)).re

theorem realIndexedTarget_lift {α : Type*} (e : α → Bits 6) (s : Shape) (M : Operator s)
    (hMr : ∀ y x, (M y x).im = 0) :
    RealProjectiveWords.liftVec (realIndexedTarget e s M) = indexedTarget e s M := by
  funext j
  apply Complex.ext
  · rfl
  · exact (target_real s M hMr (e j)).symm

theorem realIndexedTarget_normalized {α : Type*} [Fintype α] [DecidableEq α]
    (e : α → Bits 6) (he : Function.Injective e) (s : Shape) (M : Operator s)
    (hM : M ≠ 0) (hMr : ∀ y x, (M y x).im = 0)
    (hsupport : ∀ w, target s M w ≠ 0 → w ∈ Set.range e) :
    ‖(WithLp.toLp 2 (realIndexedTarget e s M) : EuclideanSpace ℝ α)‖ = 1 := by
  have hn := indexedTarget_normalized e he s M hM hsupport
  rw [← realIndexedTarget_lift e s M hMr] at hn
  have he := RealProjectiveWords.lift_norm (realIndexedTarget e s M)
  exact he.symm.trans hn

/-- Real sector control does not need complex density or physical frame inverses. -/
theorem real_local_compiler {G : Library} {n : ℕ}
    (s : Shape) (M : Operator s) (hM : M ≠ 0)
    (hMa : ∀ y x, IsAlgebraic ℚ (M y x)) (hMr : ∀ y x, (M y x).im = 0)
    (e : Option (Fin n) → Bits 6) (he : Function.Injective e)
    (hsupport : ∀ w, target s M w ≠ 0 → w ∈ Set.range e)
    (φ : Option (Fin n) → ℂ) (hφ : ∀ j, ‖φ j‖ = 1)
    (hφa : ∀ j, IsAlgebraic ℚ (φ j))
    (hφtarget : ∀ j, target s M (e j) ≠ 0 → φ j = 1)
    (S : Set (GL (Option (Fin n)) ℝ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin n)) ℝ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (hphysical : ∀ B ∈ S, ∃ T : Gadget G 6 6, ∃ ν : ℂ,
      ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧ T.matrix * framedEmbedding e φ =
        ν • (framedEmbedding e φ * B.val.map Complex.ofReal))
    (β : Gadget G 2 0) (c d : ℂ) (hβ : IsOddCap β c d) (hcd : c*d ≠ 0) :
    LocalCompiler G s M β (kappa s M c d) := by
  have hφnz : ∀ j, φ j ≠ 0 := by
    intro j hj
    have h := hφ j
    simp [hj] at h
  obtain ⟨hc,hd⟩ := oddCap_algebraic β c d hβ
  apply RealScalarResource.local_resource (framedEmbedding e φ)
    (framedEmbedding_norm e he φ hφ) ?_ S halg hdense hphysical
    (realIndexedTarget e s M)
    (fun j => (FixedAlgebraicApproximation.algebraic_re_im _ (target_algebraic s M hMa (e j))).1)
    (realIndexedTarget_normalized e he s M hM hMr hsupport)
    (extractor s β) (kappa s M c d) (kappa_ne_zero s M hM c d hcd)
    (kappa_algebraic s M hMa c d hc hd) (encodedOperator s M) ?_
  · intro j
    exact ⟨e j, φ j, hφnz j, hφa j, framedEmbedding_column e φ j⟩
  · rw [realIndexedTarget_lift e s M hMr,
      framedEmbedding_target e he φ s M hsupport hφtarget]
    exact extraction_operator s M β c d hβ

/-- One fixed complex control sector supplies every primitive in the required family. -/
theorem complex_primitive_compilers {G : Library} {n : ℕ}
    (e : Option (Fin n) → Bits 6) (he : Function.Injective e)
    (hcover : ∀ w, SelectedSectorWords.weight w = 3 → w ∈ Set.range e)
    (φ : Option (Fin n) → ℂ) (hφ : ∀ j, ‖φ j‖ = 1)
    (hφa : ∀ j, IsAlgebraic ℚ (φ j))
    (hφweight : ∀ j, SelectedSectorWords.weight (e j) = 3 → φ j = 1)
    (S : Set (GL (Option (Fin n)) ℂ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin n)) ℂ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (hphysical : ∀ B ∈ S, ∃ T : Gadget G 6 6, ∃ ν : ℂ,
      ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧
        T.matrix * framedEmbedding e φ = ν • (framedEmbedding e φ * B.val))
    (β : Gadget G 2 0) (c d : ℂ) (hβ : IsOddCap β c d) (hcd : c*d ≠ 0) :
    ∀ P : ResourcePrimitives.Primitive,
      LocalCompiler G (ResourcePrimitives.shape P) (ResourcePrimitives.matrix P) β
        (kappa (ResourcePrimitives.shape P) (ResourcePrimitives.matrix P) c d) := by
  intro P
  exact complex_local_compiler _ _ (ResourcePrimitives.matrix_ne_zero P)
    (ResourcePrimitives.matrix_algebraic P) e he
    (fun w hw => hcover w (target_support _ _ w hw)) φ hφ hφa
    (fun j hj => hφweight j (target_support _ _ (e j) hj))
    S halg hdense hphysical β c d hβ hcd

/-- The real control alternative supplies the same full-input physical primitive family. -/
theorem real_primitive_compilers {G : Library} {n : ℕ}
    (e : Option (Fin n) → Bits 6) (he : Function.Injective e)
    (hcover : ∀ w, SelectedSectorWords.weight w = 3 → w ∈ Set.range e)
    (φ : Option (Fin n) → ℂ) (hφ : ∀ j, ‖φ j‖ = 1)
    (hφa : ∀ j, IsAlgebraic ℚ (φ j))
    (hφweight : ∀ j, SelectedSectorWords.weight (e j) = 3 → φ j = 1)
    (S : Set (GL (Option (Fin n)) ℝ))
    (halg : ∀ A ∈ S, ∀ i j, IsAlgebraic ℚ (A.val i j))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Option (Fin n)) ℝ,
      Q.toPGL ∈ closure (Matrix.ProjGenLinGroup.mk '' S))
    (hphysical : ∀ B ∈ S, ∃ T : Gadget G 6 6, ∃ ν : ℂ,
      ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧ T.matrix * framedEmbedding e φ =
        ν • (framedEmbedding e φ * B.val.map Complex.ofReal))
    (β : Gadget G 2 0) (c d : ℂ) (hβ : IsOddCap β c d) (hcd : c*d ≠ 0) :
    ∀ P : ResourcePrimitives.Primitive,
      LocalCompiler G (ResourcePrimitives.shape P) (ResourcePrimitives.matrix P) β
        (kappa (ResourcePrimitives.shape P) (ResourcePrimitives.matrix P) c d) := by
  intro P
  exact real_local_compiler _ _ (ResourcePrimitives.matrix_ne_zero P)
    (ResourcePrimitives.matrix_algebraic P) (ResourcePrimitives.matrix_real P) e he
    (fun w hw => hcover w (target_support _ _ w hw)) φ hφ hφa
    (fun j hj => hφweight j (target_support _ _ (e j) hj))
    S halg hdense hphysical β c d hβ hcd

/-- The paper's entire fixed family, with every algebraic/real/nonzero target
obligation discharged rather than included in the hypothesis. -/
theorem primitive_certificate {G : Library} (P : ResourcePrimitives.Primitive)
    (β : Gadget G 2 0) (c d : ℂ) (hβ : IsOddCap β c d) (hcd : c*d ≠ 0) :
    let s := ResourcePrimitives.shape P
    let M := ResourcePrimitives.matrix P
    (∀ w, IsAlgebraic ℚ (target s M w)) ∧
    (∀ w, (target s M w).im = 0) ∧
    ‖(WithLp.toLp 2 (target s M) : EuclideanSpace ℂ (Bits 6))‖ = 1 ∧
    (∀ w, target s M w ≠ 0 → SelectedSectorWords.weight w = 3) ∧
    kappa s M c d ≠ 0 ∧ IsAlgebraic ℚ (kappa s M c d) ∧
    gadgetOperator (extractor s β) (WithLp.toLp 2 (target s M)) =
      kappa s M c d • encodedOperator s M :=
  resource_certificate (ResourcePrimitives.shape P) (ResourcePrimitives.matrix P)
    (ResourcePrimitives.matrix_ne_zero P) (ResourcePrimitives.matrix_algebraic P)
    (ResourcePrimitives.matrix_real P) β c d hβ hcd

end AmplitudeNorm.DualRailResource
