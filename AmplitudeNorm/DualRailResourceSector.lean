import AmplitudeNorm.DualRailExtraction
import AmplitudeNorm.CliffordFrameAlgebraic
import AmplitudeNorm.FixedAlgebraicApproximation

/-! Resource coordinates in the exact twenty- and thirty-two-dimensional
computational sectors, including the scalar-normalized real diagonal frame. -/
noncomputable section
namespace AmplitudeNorm.DualRailResource
open scoped BigOperators

/-- Inclusion of a selected set of computational basis rays. -/
def basisEmbedding {α β : Type*} (e : α → β) : Matrix β α ℂ := by
  classical
  exact fun y a => if y = e a then 1 else 0

@[simp] theorem basisEmbedding_on {α β : Type*} [Fintype α]
    (e : α → β) (he : Function.Injective e) (v : α → ℂ) (a : α) :
    (basisEmbedding e).mulVec v (e a) = v a := by
  classical
  simp [basisEmbedding, Matrix.mulVec, dotProduct, he.eq_iff]

theorem basisEmbedding_off {α β : Type*} [Fintype α]
    (e : α → β) (v : α → ℂ) (y : β) (hy : y ∉ Set.range e) :
    (basisEmbedding e).mulVec v y = 0 := by
  classical
  have hn : ∀ a, y ≠ e a := fun a ha => hy ⟨a,ha.symm⟩
  simp [basisEmbedding, Matrix.mulVec, dotProduct, hn]

theorem basisEmbedding_norm {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α → β) (he : Function.Injective e) (v : EuclideanSpace ℂ α) :
    ‖Matrix.toEuclideanLin (basisEmbedding e) v‖ = ‖v‖ := by
  classical
  have hs : ∑ y : β, ‖(basisEmbedding e).mulVec v y‖ ^ 2 = ∑ a : α, ‖v a‖ ^ 2 := by
    calc
      _ = ∑ y ∈ Finset.univ.image e, ‖(basisEmbedding e).mulVec v y‖ ^ 2 := by
        apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
        intro y hy hnot
        have hn : y ∉ Set.range e := by simpa using hnot
        rw [basisEmbedding_off e v y hn, norm_zero, zero_pow (by omega)]
      _ = ∑ a : α, ‖(basisEmbedding e).mulVec v (e a)‖ ^ 2 :=
        Finset.sum_image (fun a _ b _ h => he h)
      _ = _ := by simp only [basisEmbedding_on e he]
  have hh : ‖Matrix.toEuclideanLin (basisEmbedding e) v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2]
    exact hs
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (basisEmbedding e) v), norm_nonneg v]

theorem basisEmbedding_column {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (e : α → β) (a : α) :
    (basisEmbedding e).mulVec (Pi.single a 1) = Pi.single (e a) 1 := by
  ext y
  simp [basisEmbedding, Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm]

/-- Coefficientwise restriction to an arbitrary injectively indexed basis. -/
def indexedTarget {α : Type*} (e : α → Bits 6) (s : Shape) (M : Operator s) : α → ℂ :=
  fun a => target s M (e a)

theorem indexedTarget_embedding {α : Type*} [Fintype α]
    (e : α → Bits 6) (he : Function.Injective e) (s : Shape) (M : Operator s)
    (hsupport : ∀ w, target s M w ≠ 0 → w ∈ Set.range e) :
    (basisEmbedding e).mulVec (indexedTarget e s M) = target s M := by
  funext w
  by_cases hw : w ∈ Set.range e
  · obtain ⟨a,rfl⟩ := hw
    exact basisEmbedding_on e he _ a
  · rw [basisEmbedding_off e _ w hw]
    by_contra h
    exact hw (hsupport w (Ne.symm h))

theorem indexedTarget_normalized {α : Type*} [Fintype α] [DecidableEq α]
    (e : α → Bits 6) (he : Function.Injective e) (s : Shape) (M : Operator s)
    (hM : M ≠ 0) (hsupport : ∀ w, target s M w ≠ 0 → w ∈ Set.range e) :
    ‖(WithLp.toLp 2 (indexedTarget e s M) : EuclideanSpace ℂ α)‖ = 1 := by
  rw [← basisEmbedding_norm e he]
  change ‖(WithLp.toLp 2 ((basisEmbedding e).mulVec (indexedTarget e s M)) :
    EuclideanSpace ℂ (Bits 6))‖ = 1
  rw [indexedTarget_embedding e he s M hsupport]
  exact target_normalized s M hM

def sectorEmbedding (E : Finset (Bits 6)) : Matrix (Bits 6) E ℂ :=
  basisEmbedding Subtype.val

def sectorTarget (E : Finset (Bits 6)) (s : Shape) (M : Operator s) : E → ℂ :=
  fun w => target s M w.val

theorem sectorEmbedding_norm (E : Finset (Bits 6)) (v : EuclideanSpace ℂ E) :
    ‖Matrix.toEuclideanLin (sectorEmbedding E) v‖ = ‖v‖ :=
  basisEmbedding_norm _ Subtype.val_injective v

theorem sectorEmbedding_target (E : Finset (Bits 6)) (s : Shape) (M : Operator s)
    (hE : ∀ w, target s M w ≠ 0 → w ∈ E) :
    (sectorEmbedding E).mulVec (sectorTarget E s M) = target s M := by
  ext w
  by_cases hw : w ∈ E
  · exact basisEmbedding_on _ Subtype.val_injective _ ⟨w,hw⟩
  · have hn : w ∉ Set.range (Subtype.val : E → Bits 6) := by
      rintro ⟨z,rfl⟩
      exact hw z.property
    rw [sectorEmbedding, basisEmbedding_off _ _ _ hn]
    by_contra h
    exact hw (hE w (Ne.symm h))

theorem sectorTarget_normalized (E : Finset (Bits 6)) (s : Shape) (M : Operator s)
    (hM : M ≠ 0) (hE : ∀ w, target s M w ≠ 0 → w ∈ E) :
    ‖(WithLp.toLp 2 (sectorTarget E s M) : EuclideanSpace ℂ E)‖ = 1 := by
  rw [← sectorEmbedding_norm E]
  change ‖(WithLp.toLp 2 ((sectorEmbedding E).mulVec (sectorTarget E s M)) :
    EuclideanSpace ℂ (Bits 6))‖ = 1
  rw [sectorEmbedding_target E s M hE]
  exact target_normalized s M hM

theorem target_mem_sixWeight (s : Shape) (M : Operator s) (w : Bits 6)
    (hw : target s M w ≠ 0) : w ∈ SelectedSectorWords.sixWeight := by
  simpa [SelectedSectorWords.sixWeight, SelectedSectorWords.sector] using target_support s M w hw

theorem target_mem_sixOdd (s : Shape) (M : Operator s) (w : Bits 6)
    (hw : target s M w ≠ 0) : w ∈ SelectedSectorWords.sixOdd := by
  simp [SelectedSectorWords.sixOdd, SelectedSectorWords.sector, target_support s M w hw]

theorem sixWeight_target_normalized (s : Shape) (M : Operator s) (hM : M ≠ 0) :
    ‖(WithLp.toLp 2 (sectorTarget SelectedSectorWords.sixWeight s M) :
      EuclideanSpace ℂ SelectedSectorWords.sixWeight)‖ = 1 :=
  sectorTarget_normalized _ s M hM (target_mem_sixWeight s M)

theorem sixOdd_target_normalized (s : Shape) (M : Operator s) (hM : M ≠ 0) :
    ‖(WithLp.toLp 2 (sectorTarget SelectedSectorWords.sixOdd s M) :
      EuclideanSpace ℂ SelectedSectorWords.sixOdd)‖ = 1 :=
  sectorTarget_normalized _ s M hM (target_mem_sixOdd s M)

def realSectorTarget (E : Finset (Bits 6)) (s : Shape) (M : Operator s) : E → ℝ :=
  fun w => (target s M w.val).re

theorem realSectorTarget_lift (E : Finset (Bits 6)) (s : Shape) (M : Operator s)
    (hM : ∀ y x, (M y x).im = 0) :
    (fun w => (realSectorTarget E s M w : ℂ)) = sectorTarget E s M := by
  funext w
  apply Complex.ext
  · rfl
  · exact (target_real s M hM w.val).symm

theorem realSectorTarget_algebraic (E : Finset (Bits 6)) (s : Shape) (M : Operator s)
    (hM : ∀ y x, IsAlgebraic ℚ (M y x)) (w : E) :
    IsAlgebraic ℚ (realSectorTarget E s M w) :=
  (FixedAlgebraicApproximation.algebraic_re_im _ (target_algebraic s M hM w.val)).1

theorem realSectorTarget_normalized (E : Finset (Bits 6)) (s : Shape) (M : Operator s)
    (hM : M ≠ 0) (hMr : ∀ y x, (M y x).im = 0)
    (hE : ∀ w, target s M w ≠ 0 → w ∈ E) :
    ‖(WithLp.toLp 2 (realSectorTarget E s M) : EuclideanSpace ℝ E)‖ = 1 := by
  have he := sectorTarget_normalized E s M hM hE
  have hs : ‖(WithLp.toLp 2 (realSectorTarget E s M) : EuclideanSpace ℝ E)‖ ^ 2 =
      ‖(WithLp.toLp 2 (sectorTarget E s M) : EuclideanSpace ℂ E)‖ ^ 2 := by
    rw [← realSectorTarget_lift E s M hMr]
    simp only [PiLp.norm_sq_eq_of_L2, Complex.norm_real]
  rw [he] at hs
  nlinarith [norm_nonneg (WithLp.toLp 2 (realSectorTarget E s M) : EuclideanSpace ℝ E)]

/-- The concrete compiler coordinate types have the exact sector dimensions. -/
def weightCoordinates : Option (Fin 19) ≃ SelectedSectorWords.sixWeight :=
  Fintype.equivOfCardEq (by simp [SelectedSectorWords.sixWeight_card])

def oddCoordinates : Option (Fin 31) ≃ SelectedSectorWords.sixOdd :=
  Fintype.equivOfCardEq (by simp [SelectedSectorWords.sixOdd_card])

def weightBasis : Option (Fin 19) → Bits 6 := fun j => (weightCoordinates j).val
def oddBasis : Option (Fin 31) → Bits 6 := fun j => (oddCoordinates j).val

theorem weightBasis_injective : Function.Injective weightBasis :=
  Subtype.val_injective.comp weightCoordinates.injective

theorem oddBasis_injective : Function.Injective oddBasis :=
  Subtype.val_injective.comp oddCoordinates.injective

theorem target_range_weightBasis (s : Shape) (M : Operator s) (w : Bits 6)
    (hw : target s M w ≠ 0) : w ∈ Set.range weightBasis := by
  let z : SelectedSectorWords.sixWeight := ⟨w,target_mem_sixWeight s M w hw⟩
  exact ⟨weightCoordinates.symm z, congrArg Subtype.val (weightCoordinates.apply_symm_apply z)⟩

theorem target_range_oddBasis (s : Shape) (M : Operator s) (w : Bits 6)
    (hw : target s M w ≠ 0) : w ∈ Set.range oddBasis := by
  let z : SelectedSectorWords.sixOdd := ⟨w,target_mem_sixOdd s M w hw⟩
  exact ⟨oddCoordinates.symm z, congrArg Subtype.val (oddCoordinates.apply_symm_apply z)⟩

/-- Common scalar removal does not change diagonal conjugation. -/
def frameValue (V : DiagonalUnaryFrame) (w : Bits 6) : ℂ :=
  (V.entry false ^ 3 * V.entry true ^ 3)⁻¹ * V.tensorEntry w

theorem frameValue_norm (V : DiagonalUnaryFrame) (w : Bits 6) : ‖frameValue V w‖ = 1 := by
  simp [frameValue, norm_inv, norm_pow, V.unit_modulus, V.norm_tensorEntry]

theorem frameValue_algebraic (V : DiagonalUnaryFrame)
    (hV : ∀ b, IsAlgebraic ℚ (V.entry b)) (w : Bits 6) :
    IsAlgebraic ℚ (frameValue V w) := by
  apply IsAlgebraic.mul
  · exact ((hV false).pow 3 |>.mul ((hV true).pow 3)).inv
  · exact CliffordAlgebraic.algebraic_prod _ _ (fun i hi => hV (w i))

theorem tensorEntry_weight_three (V : DiagonalUnaryFrame) (w : Bits 6)
    (hw : SelectedSectorWords.weight w = 3) :
    V.tensorEntry w = V.entry false ^ 3 * V.entry true ^ 3 := by
  have h := CliffordFrameAlgebraic.normalized_tensor_power V w
  rw [CliffordFrameAlgebraic.normalized_tensorEntry] at h
  have hw' : CliffordFrameAlgebraic.weight w = 3 := hw
  rw [hw', div_pow] at h
  have h0 := CliffordFrameAlgebraic.entry_ne_zero V false
  field_simp at h
  exact h

theorem frameValue_weight_three (V : DiagonalUnaryFrame) (w : Bits 6)
    (hw : SelectedSectorWords.weight w = 3) : frameValue V w = 1 := by
  rw [frameValue, tensorEntry_weight_three V w hw]
  exact inv_mul_cancel₀ (mul_ne_zero
    (pow_ne_zero _ (CliffordFrameAlgebraic.entry_ne_zero V false))
    (pow_ne_zero _ (CliffordFrameAlgebraic.entry_ne_zero V true)))

theorem frameValue_target (V : DiagonalUnaryFrame) (s : Shape) (M : Operator s) :
    (fun w => frameValue V w * target s M w) = target s M := by
  funext w
  by_cases h : target s M w = 0
  · simp [h]
  · rw [frameValue_weight_three V w (target_support s M w h), one_mul]

/-- Exact sector preservation is precisely the intertwining needed by the
resource compiler when the frame is the computational basis. -/
theorem sectorEmbedding_intertwines (E : Finset (Bits 6)) (A : QMatrix 6)
    (hA : PhysicalRestrictionClosure.Preserves E A) :
    A * sectorEmbedding E = sectorEmbedding E * PhysicalRestrictionClosure.restrict E A := by
  classical
  ext w j
  have hleft : (A * sectorEmbedding E) w j = A w j.val := by
    simp [Matrix.mul_apply, sectorEmbedding, basisEmbedding]
  rw [hleft]
  by_cases hw : w ∈ E
  · change A w j.val = (basisEmbedding (Subtype.val : E → Bits 6)).mulVec
      (fun i => A i.val j.val) w
    exact (basisEmbedding_on (Subtype.val : E → Bits 6) Subtype.val_injective
      (fun i : E => A i.val j.val) ⟨w,hw⟩).symm
  · have hn : w ∉ Set.range (Subtype.val : E → Bits 6) := by
      rintro ⟨z,rfl⟩
      exact hw z.property
    change A w j.val = (basisEmbedding (Subtype.val : E → Bits 6)).mulVec
      (fun i => A i.val j.val) w
    rw [basisEmbedding_off _ _ _ hn]
    exact hA w j.val hw j.property

/-- Sector-coordinate certificate ready for either exact control sector. -/
theorem sector_extraction_operator {G : Library} (E : Finset (Bits 6))
    (s : Shape) (M : Operator s) (hE : ∀ w, target s M w ≠ 0 → w ∈ E)
    (β : Gadget G 2 0) (c d : ℂ) (hβ : IsOddCap β c d) :
    PhysicalExtraction.gadgetOperator (extractor s β)
      (WithLp.toLp 2 ((sectorEmbedding E).mulVec (sectorTarget E s M))) =
        kappa s M c d • encodedOperator s M := by
  rw [sectorEmbedding_target E s M hE]
  exact extraction_operator s M β c d hβ

end AmplitudeNorm.DualRailResource
