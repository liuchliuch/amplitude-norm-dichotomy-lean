import AmplitudeNorm.PhysicalOddExistence
import AmplitudeNorm.PhysicalControlIntegration

/-! Exact sector restrictions of actual forward gadgets and their reversible closure.
Invertibility in a closed semigroup is not assumed to imply physical inversion. -/
namespace AmplitudeNorm.PhysicalRestrictionClosure
open scoped Matrix.Norms.L2Operator
open Matrix

section Sector
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact invariance, with no leakage from the chosen computational sector. -/
def Preserves (s : Finset ι) (M : Matrix ι ι ℂ) : Prop :=
  ∀ i j, i ∉ s → j ∈ s → M i j = 0

noncomputable def restrict (s : Finset ι) (M : Matrix ι ι ℂ) :
    Matrix {i // i ∈ s} {i // i ∈ s} ℂ := M.submatrix Subtype.val Subtype.val

@[simp] theorem restrict_apply (s : Finset ι) (M : Matrix ι ι ℂ) (i j : {i // i ∈ s}) :
    restrict s M i j = M i j := rfl

theorem preserves_one (s : Finset ι) : Preserves s 1 := by
  intro i j hi hj
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  simp [hij]

theorem preserves_mul (s : Finset ι) {A B : Matrix ι ι ℂ}
    (hA : Preserves s A) (hB : Preserves s B) : Preserves s (A*B) := by
  intro i j hi hj
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hs : k ∈ s
  · rw [hA i k hi hs,zero_mul]
  · rw [hB k j hs hj,mul_zero]

theorem preserves_smul (s : Finset ι) {A : Matrix ι ι ℂ} (hA : Preserves s A) (z : ℂ) :
    Preserves s (z • A) := by
  intro i j hi hj
  simp [hA i j hi hj]

@[simp] theorem restrict_one (s : Finset ι) : restrict s 1 = 1 := by
  classical
  ext i j
  simp only [restrict_apply,Matrix.one_apply,Subtype.ext_iff]

@[simp] theorem restrict_smul (s : Finset ι) (A : Matrix ι ι ℂ) (z : ℂ) :
    restrict s (z • A) = z • restrict s A := rfl

theorem restrict_mul (s : Finset ι) (A B : Matrix ι ι ℂ) (hB : Preserves s B) :
    restrict s (A*B) = restrict s A * restrict s B := by
  classical
  ext i j
  simp only [restrict_apply,Matrix.mul_apply]
  let f : ι → ℂ := fun k => A i k * B k j
  change ∑ k, f k = ∑ k : {k // k ∈ s}, f k
  rw [Finset.sum_coe_sort s f]
  symm
  apply Finset.sum_subset (Finset.subset_univ s)
  intro k hk hs
  change A i k * B k j = 0
  rw [hB k j hs j.property,mul_zero]

theorem isClosed_preserves (s : Finset ι) : IsClosed {M : Matrix ι ι ℂ | Preserves s M} := by
  unfold Preserves
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop : Continuous (fun M : Matrix ι ι ℂ => M i j)) continuous_const

end Sector

/-- Every element has a physical witness preserving the sector exactly. -/
noncomputable def actualRestrictions (G : Library) {n : ℕ} (s : Finset (Bits n)) :
    Submonoid (Matrix {i // i ∈ s} {i // i ∈ s} ℂ) where
  carrier := {M | ∃ T : Gadget G n n, Preserves s T.matrix ∧
    ∃ z : ℂ, z ≠ 0 ∧ M = z • restrict s T.matrix}
  one_mem' := by
    refine ⟨GadgetNetwork.identity G n, ?_,1,one_ne_zero,?_⟩
    · rw [GadgetNetwork.identity_matrix]; exact preserves_one s
    · simp [GadgetNetwork.identity_matrix]
  mul_mem' := by
    rintro A B ⟨T,hT,z,hz,rfl⟩ ⟨U,hU,w,hw,rfl⟩
    refine ⟨GadgetComposition.compose U T, ?_,z*w,mul_ne_zero hz hw,?_⟩
    · rw [GadgetComposition.compose_matrix]; exact preserves_mul s hT hU
    · rw [GadgetComposition.compose_matrix,restrict_mul s _ _ hU]
      simp [smul_smul,mul_comm]

/-- Matrix closure only after restricting actual exactly invariant gadgets. -/
noncomputable def restrictionClosure (G : Library) {n : ℕ} (s : Finset (Bits n)) :
    Submonoid (Matrix {i // i ∈ s} {i // i ∈ s} ℂ) := (actualRestrictions G s).topologicalClosure

section Reversible
variable {A : Type*} [Monoid A]

/-- The reversible part records both directions explicitly; no semigroup inversion axiom. -/
def reversibleCore (S : Submonoid A) : Subgroup Aˣ where
  carrier := {u | (u : A) ∈ S ∧ ((u⁻¹ : Aˣ) : A) ∈ S}
  one_mem' := ⟨S.one_mem,S.one_mem⟩
  mul_mem' := by
    rintro u v ⟨hu,hiu⟩ ⟨hv,hiv⟩
    exact ⟨S.mul_mem hu hv, by simpa using S.mul_mem hiv hiu⟩
  inv_mem' := by
    rintro u ⟨hu,hiu⟩
    exact ⟨hiu,by simpa using hu⟩

@[simp] theorem mem_reversibleCore (S : Submonoid A) (u : Aˣ) :
    u ∈ reversibleCore S ↔ (u : A) ∈ S ∧ ((u⁻¹ : Aˣ) : A) ∈ S := Iff.rfl

theorem isClosed_reversibleCore [TopologicalSpace A] [ContinuousMul A]
    (S : Submonoid A) (hS : IsClosed (S : Set A)) : IsClosed (reversibleCore S : Set Aˣ) :=
  (hS.preimage Units.continuous_val).inter (hS.preimage Units.continuous_coe_inv)
end Reversible

section ExponentialBridge
open ClosedSubgroupLie
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]
noncomputable local instance : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A

/-- Both time directions of a physical flow supply an element of the reversible core. -/
theorem exponential_in_reversibleCore (S : Submonoid A) (X : A)
    (hX : IsGenerator S X) (t : ℝ) :
    ∃ u ∈ reversibleCore S, (u : A) = NormedSpace.exp (t • X) := by
  let u : Aˣ :=
    { val := NormedSpace.exp (t • X)
      inv := NormedSpace.exp (-(t • X))
      val_inv := by
        rw [← NormedSpace.exp_add_of_commute (Commute.refl (t • X)).neg_right,
          add_neg_cancel,NormedSpace.exp_zero]
      inv_val := by
        rw [← NormedSpace.exp_add_of_commute (Commute.refl (t • X)).neg_left,
          neg_add_cancel,NormedSpace.exp_zero] }
  refine ⟨u,⟨hX t,?_⟩,rfl⟩
  change NormedSpace.exp (-(t • X)) ∈ S
  simpa only [neg_smul] using hX (-t)

/-- The real Lie algebra is derived from the actual closed semigroup's reversible flows. -/
theorem reversible_generator_iff (S : Submonoid A) (hS : IsClosed (S : Set A)) (X : A) :
    X ∈ closedUnitsLieSubalgebra (reversibleCore S) (isClosed_reversibleCore S hS) ↔
      IsGenerator S X := by
  rw [mem_closedUnitsLieSubalgebra_iff]
  constructor
  · intro h t
    obtain ⟨u,hu,he⟩ := h t
    rw [← he]
    exact hu.1
  · intro h t
    exact exponential_in_reversibleCore S X h t
end ExponentialBridge

/-- A genuine relatively closed GL subgroup backed by exact-sector forward approximants. -/
noncomputable def sectorGroup (G : Library) {n : ℕ} (s : Finset (Bits n)) :
    Subgroup (Matrix {i // i ∈ s} {i // i ∈ s} ℂ)ˣ :=
  reversibleCore (restrictionClosure G s)

theorem isClosed_sectorGroup (G : Library) {n : ℕ} (s : Finset (Bits n)) :
    IsClosed (sectorGroup G s : Set (Matrix {i // i ∈ s} {i // i ∈ s} ℂ)ˣ) :=
  isClosed_reversibleCore _ isClosed_closure

/-- Membership entails physical forward approximation in both directions, not a
claim that arbitrary invertible semigroup members have available inverses. -/
theorem sectorGroup_physical {G : Library} {n : ℕ} (s : Finset (Bits n))
    (u : (Matrix {i // i ∈ s} {i // i ∈ s} ℂ)ˣ) (hu : u ∈ sectorGroup G s) :
    (u : Matrix {i // i ∈ s} {i // i ∈ s} ℂ) ∈ closure (actualRestrictions G s : Set _) ∧
    ((u⁻¹ : (Matrix {i // i ∈ s} {i // i ∈ s} ℂ)ˣ) : Matrix {i // i ∈ s} {i // i ∈ s} ℂ)
      ∈ closure (actualRestrictions G s : Set _) := hu

end AmplitudeNorm.PhysicalRestrictionClosure
