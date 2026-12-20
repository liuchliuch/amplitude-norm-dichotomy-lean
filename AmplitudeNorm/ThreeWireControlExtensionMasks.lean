import AmplitudeNorm.ConditionalPairingLift
import AmplitudeNorm.PhysicalTensorFlows

/-! Algebraic amplification of local one-bit transitions by two-bit ZZ controls.
Every operation below takes place in a real Lie algebra; it is not a gate constructor. -/
namespace AmplitudeNorm.ThreeWireControlExtensionMasks
open ConditionalHopping
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable def transition (v : Bool) : Matrix Bool Bool ℂ := Matrix.single v (!v) 1
noncomputable def flipFactors {n : ℕ} (a : Fin n) (S : Finset (Fin n)) (v : Bool) :=
  fun i => if i=a then transition v else if i∈S then z else (1 : Matrix Bool Bool ℂ)
noncomputable def maskedFlip {n : ℕ} (a : Fin n) (S : Finset (Fin n)) (v : Bool) : QMatrix n :=
  productMatrix (flipFactors a S v)
noncomputable def zzFactors {n : ℕ} (a c : Fin n) :=
  fun i => if i=a ∨ i=c then z else (1 : Matrix Bool Bool ℂ)
noncomputable def zz {n : ℕ} (a c : Fin n) : QMatrix n := productMatrix (zzFactors a c)

theorem z_transition (v : Bool) : z * transition v - transition v * z =
    (if v then (-2 : ℝ) else 2) • transition v := by
  ext y x
  cases v <;> cases y <;> cases x <;>
    norm_num [z,transition,Matrix.mul_apply,Matrix.single,Matrix.diagonal,Complex.real_smul]

theorem masked_bracket {n : ℕ} (a c : Fin n) (S : Finset (Fin n)) (v : Bool)
    (hac : a ≠ c) (hc : c ∉ S) :
    ⁅zz a c, maskedFlip a S v⁆ =
      (if v then (-2 : ℝ) else 2) • maskedFlip a (insert c S) v := by
  classical
  have h1 : (fun i => zzFactors a c i * flipFactors a S v i) =
      Function.update (flipFactors a (insert c S) v) a (z * transition v) := by
    funext i
    by_cases ha : i=a
    · subst i; simp [zzFactors,flipFactors]
    · by_cases hc' : i=c
      · subst i; simp [zzFactors,flipFactors,hac.symm,hc]
      · simp [zzFactors,flipFactors,ha,hc',Function.update_of_ne ha]
  have h2 : (fun i => flipFactors a S v i * zzFactors a c i) =
      Function.update (flipFactors a (insert c S) v) a (transition v * z) := by
    funext i
    by_cases ha : i=a
    · subst i; simp [zzFactors,flipFactors]
    · by_cases hc' : i=c
      · subst i; simp [zzFactors,flipFactors,hac.symm,hc]
      · simp [zzFactors,flipFactors,ha,hc',Function.update_of_ne ha]
  change productMatrix (zzFactors a c) * productMatrix (flipFactors a S v) -
    productMatrix (flipFactors a S v) * productMatrix (zzFactors a c) = _
  rw [productMatrix_mul,productMatrix_mul,h1,h2,← productMatrix_sub_at,z_transition]
  have hs := productMatrix_linear_at (flipFactors a (insert c S) v) a (transition v) 0
    (if v then (-2 : ℝ) else 2) 0
  simp only [smul_zero,add_zero,zero_smul] at hs
  rw [hs]
  congr 2
  funext i
  by_cases h : i=a <;> simp [Function.update,flipFactors,h]

theorem maskedFlip_mem {n : ℕ} (L : LieSubalgebra ℝ (QMatrix n))
    (hflip : ∀ a v, maskedFlip a ∅ v ∈ L)
    (hzz : ∀ a c, a ≠ c → zz a c ∈ L)
    (a : Fin n) (S : Finset (Fin n)) (v : Bool) (ha : a ∉ S) : maskedFlip a S v ∈ L := by
  classical
  induction S using Finset.induction_on with
  | empty => exact hflip a v
  | @insert c S hc ih =>
    have hac : a ≠ c := fun h => ha (by simp [h])
    have h := L.lie_mem (hzz a c hac) (ih (fun h => ha (Finset.mem_insert_of_mem h)))
    rw [masked_bracket a c S v hac hc] at h
    have hh := L.smul_mem (if v then (-1/2 : ℝ) else 1/2) h
    cases v <;> simpa [smul_smul] using hh

noncomputable def projectedFactors {n : ℕ} (a : Fin n) (S T : Finset (Fin n))
    (v : Bool) (base : Bits n) := fun i =>
  if i=a then transition v else if i∈T then bitProjector (base i) else if i∈S then z else 1
noncomputable def projectedFlip {n : ℕ} (a : Fin n) (S T : Finset (Fin n))
    (v : Bool) (base : Bits n) : QMatrix n := productMatrix (projectedFactors a S T v base)

theorem projectedFlip_insert {n : ℕ} (a c : Fin n) (S T : Finset (Fin n))
    (v : Bool) (base : Bits n) (hac : a ≠ c) (hcS : c ∉ S) (hcT : c ∉ T) :
    projectedFlip a S (insert c T) v base =
      (1/2 : ℝ) • projectedFlip a S T v base +
        (if base c then (-1/2 : ℝ) else 1/2) • projectedFlip a (insert c S) T v base := by
  classical
  have hP : projectedFactors a S (insert c T) v base =
      Function.update (projectedFactors a S T v base) c (bitProjector (base c)) := by
    funext i
    by_cases h : i=c
    · subst i; simp [projectedFactors,hac.symm]
    · simp [projectedFactors,h]
  have hI : Function.update (projectedFactors a S T v base) c 1 = projectedFactors a S T v base := by
    funext i
    by_cases h : i=c
    · subst i; simp [projectedFactors,hac.symm,hcS,hcT]
    · simp [h]
  have hZ : Function.update (projectedFactors a S T v base) c z = projectedFactors a (insert c S) T v base := by
    funext i
    by_cases h : i=c
    · subst i; simp [projectedFactors,hac.symm,hcT]
    · simp [projectedFactors,h]
  unfold projectedFlip
  rw [hP,bitProjector_linear,productMatrix_linear_at,hI,hZ]

theorem projectedFlip_mem {n : ℕ} (L : LieSubalgebra ℝ (QMatrix n))
    (hflip : ∀ a v, maskedFlip a ∅ v ∈ L)
    (hzz : ∀ a c, a ≠ c → zz a c ∈ L)
    (T : Finset (Fin n)) (a : Fin n) (S : Finset (Fin n)) (v : Bool) (base : Bits n)
    (haS : a ∉ S) (haT : a ∉ T) (hST : Disjoint S T) : projectedFlip a S T v base ∈ L := by
  classical
  induction T using Finset.induction_on generalizing S with
  | empty => exact maskedFlip_mem L hflip hzz a S v haS
  | @insert c T hc ih =>
    have hac : a ≠ c := fun h => haT (by simp [h])
    have haT' : a ∉ T := fun h => haT (Finset.mem_insert_of_mem h)
    have hcS : c ∉ S := fun h => Finset.disjoint_left.mp hST h (by simp)
    have hST' : Disjoint S T := hST.mono_right (Finset.subset_insert _ _)
    rw [projectedFlip_insert a c S T v base hac hcS hc]
    exact L.add_mem (L.smul_mem _ (ih S haS haT' hST'))
      (L.smul_mem _ (ih (insert c S) (by simp [hac,haS]) haT'
        (Finset.disjoint_insert_left.mpr ⟨hc,hST'⟩)))

theorem single_flip_mem {n : ℕ} (L : LieSubalgebra ℝ (QMatrix n))
    (hflip : ∀ a v, maskedFlip a ∅ v ∈ L)
    (hzz : ∀ a c, a ≠ c → zz a c ∈ L)
    (a : Fin n) (x y : Bits n) (ha : y a ≠ x a)
    (hout : ∀ i, i ≠ a → y i=x i) : Matrix.single y x (1 : ℂ) ∈ L := by
  classical
  have hva : x a = !(y a) := by cases hy : y a <;> cases hx : x a <;> simp_all
  have he : projectedFlip a ∅ (Finset.univ.erase a) (y a) x = Matrix.single y x 1 := by
    rw [← productMatrix_single]
    unfold projectedFlip
    congr 1
    funext i
    by_cases hi : i=a
    · subst i; simp [projectedFactors,transition,hva]
    · simp [projectedFactors,bitProjector,hi,hout i hi]
  rw [← he]
  exact projectedFlip_mem L hflip hzz _ a ∅ _ x (by simp) (by simp) (by simp)

/-- The computational hypercube, with both orientations provided by the local controls. -/
def cube (n : ℕ) : SimpleGraph (Bits n) where
  Adj x y := ∃ a : Fin n, x a ≠ y a ∧ ∀ i, i ≠ a → x i=y i
  symm := ⟨by rintro x y ⟨a,ha,ho⟩; exact ⟨a,ha.symm,fun i hi => (ho i hi).symm⟩⟩
  loopless := ⟨by rintro x ⟨a,ha,ho⟩; exact ha rfl⟩

theorem cube_preconnected (n : ℕ) : (cube n).Preconnected := by
  classical
  intro x y
  let patch (S : Finset (Fin n)) : Bits n := fun i => if i∈S then y i else x i
  have hp (S : Finset (Fin n)) : (cube n).Reachable x (patch S) := by
    induction S using Finset.induction_on with
    | empty => simpa [patch] using SimpleGraph.Reachable.refl (G := cube n) x
    | @insert a S ha ih =>
      by_cases he : patch S = patch (insert a S)
      · exact he ▸ ih
      · apply ih.trans
        apply SimpleGraph.Adj.reachable
        refine ⟨a,?_,?_⟩
        · intro hh
          apply he
          funext i
          by_cases hi : i=a
          · subst i; exact hh
          · simp [patch,hi]
        · intro i hi; simp [patch,hi]
  simpa [patch] using hp Finset.univ

/-- Unary transitions plus pairwise ZZ controls generate every full-space real matrix unit. -/
theorem all_units {n : ℕ} (L : LieSubalgebra ℝ (QMatrix n))
    (hflip : ∀ a v, maskedFlip a ∅ v ∈ L)
    (hzz : ∀ a c, a ≠ c → zz a c ∈ L)
    (y x : Bits n) (hyx : y ≠ x) : Matrix.single y x (1 : ℂ) ∈ L := by
  obtain ⟨p⟩ := cube_preconnected n y x
  induction p with
  | nil => exact (hyx rfl).elim
  | @cons i k j hik p ih =>
    obtain ⟨a,ha,ho⟩ := hik
    have hedge := single_flip_mem L hflip hzz a k i ha ho
    by_cases hkj : k=j
    · subst k; exact hedge
    · rw [← MatrixUnitControl.bracket_single_chain i k j hyx]
      exact L.lie_mem hedge (ih hkj)

end AmplitudeNorm.ThreeWireControlExtensionMasks
