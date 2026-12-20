import AmplitudeNorm.ThreeWireControlRecoveryLocalSum
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Exact arbitrary-site binary/complement coordinates for locality rigidity. -/
noncomputable section
namespace AmplitudeNorm.ThreeWireControlRecovery
open ConditionalHopping
variable {n : ℕ}

abbrev OtherBits (i : Fin n) := {j : Fin n // j ≠ i} → Bool

def insertBit (i : Fin n) (b : Bool) (s : OtherBits i) : Bits n :=
  fun j => if h : j = i then b else s ⟨j,h⟩

@[simp] theorem insertBit_self (i : Fin n) (b : Bool) (s : OtherBits i) : insertBit i b s i = b := by
  simp [insertBit]

@[simp] theorem insertBit_other (i : Fin n) (b : Bool) (s : OtherBits i) (j : Fin n) (hj : j ≠ i) :
    insertBit i b s j = s ⟨j,hj⟩ := by simp [insertBit, hj]

def splitSite (i : Fin n) : Bits n ≃ Bool × OtherBits i where
  toFun := fun x => (x i, fun j => x j)
  invFun := fun x => insertBit i x.1 x.2
  left_inv := by
    intro x
    funext j
    by_cases hj : j = i <;> simp [insertBit, hj]
  right_inv := by
    intro x
    apply Prod.ext
    · simp
    · funext j
      exact insertBit_other _ _ _ _ j.property

def siteView (i : Fin n) : QMatrix n ≃ₐ[ℂ] Matrix (Bool × OtherBits i) (Bool × OtherBits i) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (splitSite i)

@[simp] theorem siteView_apply (i : Fin n) (M : QMatrix n) (b c : Bool) (s t : OtherBits i) :
    siteView i M (b,s) (c,t) = M (insertBit i b s) (insertBit i c t) := rfl

theorem atSite_apply (i : Fin n) (B : Matrix Bool Bool ℂ) (y x : Bits n) :
    atSite i B y x = B (y i) (x i) * (if ∀ j, j ≠ i → y j = x j then 1 else 0) := by
  classical
  rw [atSite, productMatrix_update_apply]
  simp only [Matrix.one_apply]
  rw [Finset.prod_boole]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]

theorem sameExcept_self (i : Fin n) (b c : Bool) (s t : OtherBits i) :
    (∀ j, j ≠ i → insertBit i b s j = insertBit i c t j) ↔ s = t := by
  constructor
  · intro h
    funext j
    simpa only [insertBit_other _ _ _ _ j.property] using h j.val j.property
  · intro h j hj
    simp [hj, h]

/-- The chosen site's local operator is exactly A tensor identity. -/
theorem siteView_atSite_same (i : Fin n) (A : Matrix Bool Bool ℂ) :
    siteView i (atSite i A) = Matrix.kronecker A (1 : Matrix (OtherBits i) (OtherBits i) ℂ) := by
  classical
  ext ⟨b,s⟩ ⟨c,t⟩
  rw [siteView_apply, atSite_apply]
  simp only [insertBit_self, sameExcept_self, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem sameExcept_other (i j : Fin n) (hji : j ≠ i) (b c : Bool) (s t : OtherBits i) :
    (∀ k, k ≠ j → insertBit i b s k = insertBit i c t k) ↔
      b = c ∧ ∀ k : {k : Fin n // k ≠ i}, k.val ≠ j → s k = t k := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h i (Ne.symm hji)
    · intro k hk
      simpa only [insertBit_other _ _ _ _ k.property] using h k.val hk
  · rintro ⟨hbc,hst⟩ k hkj
    by_cases hki : k = i
    · subst k; simpa using hbc
    · simpa only [insertBit_other _ _ _ _ hki] using hst ⟨k,hki⟩ hkj

/-- Every other site's local operator acts only on the complementary factor. -/
theorem siteView_atSite_other (i j : Fin n) (hji : j ≠ i) (A : Matrix Bool Bool ℂ) :
    ∃ B : Matrix (OtherBits i) (OtherBits i) ℂ,
      siteView i (atSite j A) = Matrix.kronecker (1 : Matrix Bool Bool ℂ) B := by
  classical
  let B : Matrix (OtherBits i) (OtherBits i) ℂ := fun s t =>
    A (s ⟨j,hji⟩) (t ⟨j,hji⟩) *
      (if ∀ k : {k : Fin n // k ≠ i}, k.val ≠ j → s k = t k then 1 else 0)
  refine ⟨B, ?_⟩
  ext ⟨b,s⟩ ⟨c,t⟩
  rw [siteView_apply, atSite_apply]
  simp only [insertBit_other _ _ _ _ hji, sameExcept_other i j hji,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hbc : b = c <;> simp [hbc, B]

theorem siteView_complement_sum (i : Fin n) (S : Finset (Fin n)) (hi : i ∉ S)
    (c : ℂ) (A : Fin n → Matrix Bool Bool ℂ) :
    ∃ B : Matrix (OtherBits i) (OtherBits i) ℂ,
      siteView i (c • 1 + ∑ j ∈ S, atSite j (A j)) = Matrix.kronecker (1 : Matrix Bool Bool ℂ) B := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨c • 1, ?_⟩
    simp only [Finset.sum_empty, add_zero, map_smul, map_one]
    ext ⟨b,s⟩ ⟨d,t⟩
    by_cases hbd : b = d <;> by_cases hst : s = t <;>
      simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, hbd, hst]
  | @insert j S hj ih =>
    have hji : j ≠ i := fun he => hi (by simp [he])
    obtain ⟨B,hB⟩ := ih (fun h => hi (Finset.mem_insert_of_mem h))
    obtain ⟨C,hC⟩ := siteView_atSite_other i j hji (A j)
    refine ⟨C+B, ?_⟩
    have he : c • (1 : QMatrix n) + ∑ k ∈ insert j S, atSite k (A k) =
        atSite j (A j) + (c • 1 + ∑ k ∈ S, atSite k (A k)) := by
      rw [Finset.sum_insert hj]
      abel
    rw [he, map_add, hB, hC]
    ext ⟨b,s⟩ ⟨d,t⟩
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, mul_add]

/-- A nonzero local binary summand in an involution absorbs the entire matrix. -/
theorem local_sum_involution_one_site (M : QMatrix n) (c : ℂ)
    (A : Fin n → Matrix Bool Bool ℂ) (hA : ∀ j, Matrix.trace (A j) = 0)
    (he : M = c • 1 + ∑ j, atSite j (A j)) (hsq : M^2 = 1)
    (i : Fin n) (hi : A i ≠ 0) : M = atSite i (A i) := by
  classical
  obtain ⟨B,hB⟩ := siteView_complement_sum i (Finset.univ.erase i) (Finset.notMem_erase _ _) c A
  have hview : siteView i M = Matrix.kronecker (A i) (1 : Matrix (OtherBits i) (OtherBits i) ℂ) +
      Matrix.kronecker (1 : Matrix Bool Bool ℂ) B := by
    have he' : M = atSite i (A i) + (c • 1 + ∑ j ∈ Finset.univ.erase i, atSite j (A j)) := by
      rw [he, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      abel
    rw [he', map_add, siteView_atSite_same, hB]
  have hs := congrArg (siteView i) hsq
  rw [map_pow, map_one, hview] at hs
  have hz : B = 0 := (local_involution_split (A i) B (hA i) hs).resolve_left hi
  apply (siteView i).injective
  rw [hview, siteView_atSite_same, hz]
  ext ⟨b,s⟩ ⟨d,t⟩
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply]

/-- Every traceless involution in the local Pauli space acts on exactly one
site. This derives locality from the subspace premise, rather than supplying
a site assignment as an extra assumption. -/
theorem local_involution_single_site (M : QMatrix n) (hM : M ∈ localPauliSpace n)
    (ht : Matrix.trace M = 0) (hsq : M^2 = 1) :
    ∃ i : Fin n, ∃ A : Matrix Bool Bool ℂ, Matrix.trace A = 0 ∧ A ≠ 0 ∧ M = atSite i A := by
  classical
  obtain ⟨c,A,hA,he⟩ := exists_local_sum hM
  have hex : ∃ i, A i ≠ 0 := by
    by_contra hn
    push Not at hn
    have hm : M = c • 1 := by simpa [hn, atSite_zero] using he
    rw [hm, Matrix.trace_smul, Matrix.trace_one] at ht
    have hc : c = 0 := (mul_eq_zero.mp ht).resolve_right
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hm0 : M = 0 := by simp [hm, hc]
    rw [hm0, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq
    exact zero_ne_one hsq
  obtain ⟨i,hi⟩ := hex
  exact ⟨i,A i,hA i,hi,local_sum_involution_one_site M c A hA he hsq i hi⟩

end AmplitudeNorm.ThreeWireControlRecovery
