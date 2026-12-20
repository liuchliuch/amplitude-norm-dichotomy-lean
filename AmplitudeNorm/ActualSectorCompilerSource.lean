import AmplitudeNorm.DualRailResourceCompiler
import AmplitudeNorm.FramedSectorControl
import Mathlib.Analysis.Normed.Ring.Units

/-! Passing from the matrix closure of scalar-saturated actual sector maps to
projective density of actual algebraic invertible maps. A closed physical group
is not treated as a set of physical letters. -/
noncomputable section
namespace AmplitudeNorm.ActualSectorCompilerSource
open scoped MatrixGroups Matrix.Norms.L2Operator
open Matrix PhysicalRestrictionClosure
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Only actual invertible source matrices occur in this set. -/
def unitsSource (A : Set (Matrix ι ι ℂ)) : Set (GL ι ℂ) :=
  {U | (U : Matrix ι ι ℂ) ∈ A}

def scalarSaturation (A : Set (Matrix ι ι ℂ)) : Set (Matrix ι ι ℂ) :=
  {M | ∃ B ∈ A, ∃ c : ℂ, c ≠ 0 ∧ M=c • B}

/-- Invertibility is imposed after taking a small open neighborhood, not assumed
for every approximant in the original matrix closure. Arbitrary outer scalars
are removed in PGL and never enter the actual algebraic alphabet. -/
theorem matrix_to_projective_closure (A : Set (Matrix ι ι ℂ)) (U : GL ι ℂ)
    (hU : (U : Matrix ι ι ℂ) ∈ closure (scalarSaturation A)) :
    ProjGenLinGroup.mk U ∈ closure (ProjGenLinGroup.mk '' unitsSource A) := by
  have hunit : U ∈ closure (unitsSource (scalarSaturation A)) :=
    Units.isOpenMap_val.preimage_closure_subset_closure_preimage hU
  have himage := image_closure_subset_closure_image
    (show Continuous (ProjGenLinGroup.mk : GL ι ℂ → PGL(ι,ℂ)) from QuotientGroup.continuous_mk)
    (Set.mem_image_of_mem _ hunit)
  apply closure_mono ?_ himage
  rintro _ ⟨V,⟨B,hB,c,hc,hV⟩,rfl⟩
  let W : GL ι ℂ := V * GeneralLinearGroup.scalar ι (Units.mk0 c hc)⁻¹
  have hw : (W : Matrix ι ι ℂ)=B := by
    ext i j
    simp only [W,Units.val_mul,GeneralLinearGroup.coe_scalar,Units.val_inv_eq_inv_val,
      Units.val_mk0,Matrix.scalar_apply,Matrix.mul_diagonal,hV,Matrix.smul_apply,smul_eq_mul]
    field_simp
  refine ⟨W,?_,?_⟩
  · change (W : Matrix ι ι ℂ) ∈ A
    simpa only [hw] using hB
  · simp [W]

/-- Literal sector maps, with no scalar added and no limiting matrix as a letter. -/
def actualSectorMatrices (G : Library) {n : ℕ} (s : Finset (Bits n)) :
    Submonoid (Matrix s s ℂ) where
  carrier := {M | ∃ T : Gadget G n n, Preserves s T.matrix ∧ M=restrict s T.matrix}
  one_mem' := by
    refine ⟨GadgetNetwork.identity G n,?_,?_⟩
    · rw [GadgetNetwork.identity_matrix]; exact preserves_one s
    · simp [GadgetNetwork.identity_matrix]
  mul_mem' := by
    rintro A B ⟨T,hT,rfl⟩ ⟨U,hU,rfl⟩
    refine ⟨GadgetComposition.compose U T,?_,?_⟩
    · rw [GadgetComposition.compose_matrix]; exact preserves_mul s hT hU
    · rw [GadgetComposition.compose_matrix,restrict_mul s _ _ hU]

theorem actualRestrictions_eq_saturation (G : Library) {n : ℕ} (s : Finset (Bits n)) :
    (actualRestrictions G s : Set (Matrix s s ℂ)) =
      scalarSaturation (actualSectorMatrices G s) := by
  ext M
  constructor
  · rintro ⟨T,hT,c,hc,hM⟩
    exact ⟨restrict s T.matrix,⟨T,hT,rfl⟩,c,hc,hM⟩
  · rintro ⟨B,⟨T,hT,rfl⟩,c,hc,hM⟩
    exact ⟨T,hT,c,hc,hM⟩

theorem actualSector_algebraic (G : Library) {n : ℕ} (s : Finset (Bits n))
    {M : Matrix s s ℂ} (hM : M ∈ actualSectorMatrices G s) (i j : s) :
    IsAlgebraic ℚ (M i j) := by
  obtain ⟨T,hT,rfl⟩ := hM
  exact T.matrix_isAlgebraic i j

/-- A fixed mathematical coordinate change; this is not a physical gate. -/
def frameMap (u : GL ι ℂ) : Matrix ι ι ℂ →* Matrix ι ι ℂ where
  toFun M := (↑u⁻¹ : Matrix ι ι ℂ)*M*(u : Matrix ι ι ℂ)
  map_one' := by simp
  map_mul' M N := by simp [mul_assoc]

theorem frameMap_continuous (u : GL ι ℂ) : Continuous (frameMap u) := by
  change Continuous (fun M : Matrix ι ι ℂ => (↑u⁻¹ : Matrix ι ι ℂ)*M*(u : Matrix ι ι ℂ))
  fun_prop

theorem frameMap_smul (u : GL ι ℂ) (c : ℂ) (M : Matrix ι ι ℂ) :
    frameMap u (c • M)=c • frameMap u M := by
  simp [frameMap,Matrix.mul_smul,Matrix.smul_mul]

def framedSectorMatrices (G : Library) {n : ℕ} (s : Finset (Bits n))
    (u : GL s ℂ) : Submonoid (Matrix s s ℂ) :=
  (actualSectorMatrices G s).map (frameMap u)

theorem framed_closure {G : Library} {n : ℕ} (s : Finset (Bits n))
    [Nonempty s] (u : GL s ℂ) {M : Matrix s s ℂ}
    (hM : M ∈ restrictionClosure G s) :
    frameMap u M ∈ closure (scalarSaturation (framedSectorMatrices G s u)) := by
  have h := image_closure_subset_closure_image (frameMap_continuous u)
    (Set.mem_image_of_mem (frameMap u) hM)
  apply closure_mono ?_ h
  rintro _ ⟨B,⟨T,hT,c,hc,rfl⟩,rfl⟩
  exact ⟨frameMap u (restrict s T.matrix),⟨_,⟨T,hT,rfl⟩,rfl⟩,c,hc,frameMap_smul u c _⟩

theorem framed_group_matrix_closure {G : Library} {n : ℕ} (s : Finset (Bits n))
    [Nonempty s] (u V : GL s ℂ)
    (hV : V ∈ FramedSectorControl.conjugateGroup (sectorGroup G s) u) :
    (V : Matrix s s ℂ) ∈ closure (scalarSaturation (framedSectorMatrices G s u)) := by
  have hM : (u : Matrix s s ℂ)*(V : Matrix s s ℂ)*(↑u⁻¹ : Matrix s s ℂ) ∈
      restrictionClosure G s := hV.1
  have h := framed_closure s u hM
  simpa [frameMap,mul_assoc] using h

/-- Every framed reversible group point has projective approximants that are
actual invertible exactly invariant original-library sector maps. -/
theorem framed_group_projective {G : Library} {n : ℕ} (s : Finset (Bits n))
    [Nonempty s] (u V : GL s ℂ)
    (hV : V ∈ FramedSectorControl.conjugateGroup (sectorGroup G s) u) :
    ProjGenLinGroup.mk V ∈
      closure (ProjGenLinGroup.mk '' unitsSource (framedSectorMatrices G s u)) := by
  apply matrix_to_projective_closure
  have hM : (u : Matrix s s ℂ)*(V : Matrix s s ℂ)*(↑u⁻¹ : Matrix s s ℂ) ∈
      restrictionClosure G s := hV.1
  have h := framed_closure s u hM
  simpa [frameMap,mul_assoc] using h

theorem matrix_mul_algebraic {A B : Matrix ι ι ℂ}
    (hA : ∀i j, IsAlgebraic ℚ (A i j)) (hB : ∀i j, IsAlgebraic ℚ (B i j))
    (i j : ι) : IsAlgebraic ℚ ((A*B) i j) := by
  rw [Matrix.mul_apply]
  have hf (s : Finset ι) : IsAlgebraic ℚ (∑ k ∈ s,A i k*B k j) := by
    induction s using Finset.induction_on with
    | empty => simpa using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ))
    | @insert k s hk hs =>
      rw [Finset.sum_insert hk]
      exact ((hA i k).mul (hB k j)).add hs
  exact hf Finset.univ

theorem frameMap_algebraic (u : GL ι ℂ)
    (hu : ∀i j, IsAlgebraic ℚ ((u : Matrix ι ι ℂ) i j))
    (hi : ∀i j, IsAlgebraic ℚ ((↑u⁻¹ : Matrix ι ι ℂ) i j))
    {M : Matrix ι ι ℂ} (hM : ∀i j, IsAlgebraic ℚ (M i j)) :
    ∀i j, IsAlgebraic ℚ (frameMap u M i j) :=
  matrix_mul_algebraic (matrix_mul_algebraic hi hM) hu

theorem framedSector_witness {G : Library} {n : ℕ} (s : Finset (Bits n))
    (u : GL s ℂ) {M : Matrix s s ℂ} (hM : M ∈ framedSectorMatrices G s u) :
    ∃ T : Gadget G n n, Preserves s T.matrix ∧ M=frameMap u (restrict s T.matrix) := by
  obtain ⟨B,⟨T,hT,rfl⟩,rfl⟩ := hM
  exact ⟨T,hT,rfl⟩

theorem framedSector_algebraic {G : Library} {n : ℕ} (s : Finset (Bits n))
    [Nonempty s] (u : GL s ℂ)
    (hu : ∀i j, IsAlgebraic ℚ ((u : Matrix s s ℂ) i j))
    (hi : ∀i j, IsAlgebraic ℚ ((↑u⁻¹ : Matrix s s ℂ) i j))
    {M : Matrix s s ℂ} (hM : M ∈ framedSectorMatrices G s u) :
    ∀i j, IsAlgebraic ℚ (M i j) := by
  obtain ⟨T,hT,rfl⟩ := framedSector_witness s u hM
  exact frameMap_algebraic u hu hi (fun i j => T.matrix_isAlgebraic i j)

/-- Exact physical invariance is the required full-input intertwining. -/
theorem basis_intertwines {n : ℕ} (s : Finset (Bits n)) (A : QMatrix n)
    (hA : Preserves s A) :
    A * DualRailResource.basisEmbedding (Subtype.val : s → Bits n) =
      DualRailResource.basisEmbedding (Subtype.val : s → Bits n) * restrict s A := by
  classical
  open DualRailResource in
    ext w j
    have hleft : (A * basisEmbedding (Subtype.val : s → Bits n)) w j=A w j.val := by
      simp [Matrix.mul_apply,basisEmbedding]
    rw [hleft]
    by_cases hw : w ∈ s
    · change A w j.val = (basisEmbedding (Subtype.val : s → Bits n)).mulVec
        (fun i => A i.val j.val) w
      exact (basisEmbedding_on (Subtype.val : s → Bits n) Subtype.val_injective
        (fun i : s => A i.val j.val) ⟨w,hw⟩).symm
    · have hn : w ∉ Set.range (Subtype.val : s → Bits n) := by
        rintro ⟨z,rfl⟩
        exact hw z.property
      change A w j.val = (basisEmbedding (Subtype.val : s → Bits n)).mulVec
        (fun i => A i.val j.val) w
      rw [basisEmbedding_off _ _ _ hn]
      exact hA w j.val hw j.property

/-- The source alphabet has an actual forward witness with scalar exactly one.
Only the fixed coordinates are conjugated. -/
theorem framedSector_physical {G : Library} {n : ℕ} (s : Finset (Bits n))
    (u : GL s ℂ) {B : Matrix s s ℂ} (hB : B ∈ framedSectorMatrices G s u) :
    ∃ T : Gadget G n n, Preserves s T.matrix ∧
      T.matrix * (DualRailResource.basisEmbedding (Subtype.val : s → Bits n) * (u : Matrix s s ℂ)) =
      (DualRailResource.basisEmbedding (Subtype.val : s → Bits n) * (u : Matrix s s ℂ)) * B := by
  obtain ⟨T,hT,rfl⟩ := framedSector_witness s u hB
  refine ⟨T,hT,?_⟩
  rw [←Matrix.mul_assoc,basis_intertwines s T.matrix hT]
  change (DualRailResource.basisEmbedding (Subtype.val : s → Bits n) * restrict s T.matrix) * (u : Matrix s s ℂ) =
    (DualRailResource.basisEmbedding (Subtype.val : s → Bits n) * (u : Matrix s s ℂ)) *
      ((↑u⁻¹ : Matrix s s ℂ) * restrict s T.matrix * (u : Matrix s s ℂ))
  have hc (M : Matrix s s ℂ) : (u : Matrix s s ℂ) * ((↑u⁻¹ : Matrix s s ℂ)*M)=M := by
    rw [←mul_assoc,Units.mul_inv,one_mul]
  simp only [Matrix.mul_assoc,hc]

end AmplitudeNorm.ActualSectorCompilerSource
