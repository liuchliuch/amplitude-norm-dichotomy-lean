import AmplitudeNorm.PhysicalSectorHopping

/-! Pure real-Lie constructions from actual oriented hopping generators.
Tensor factors and masks here are mathematical matrices, never extra gates. -/
namespace AmplitudeNorm.ConditionalHopping
open scoped BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable def productMatrix {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) : QMatrix n :=
  fun y x => ∏ i, A i (y i) (x i)

theorem productMatrix_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    productMatrix A * productMatrix B = productMatrix (fun i => A i * B i) := by
  classical
  ext y x
  simp only [Matrix.mul_apply, productMatrix, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i b => A i (y i) b * B i b (x i))).symm

theorem productMatrix_sub_at {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ)
    (c : Fin n) (B C : Matrix Bool Bool ℂ) :
    productMatrix (Function.update A c (B-C)) =
      productMatrix (Function.update A c B) - productMatrix (Function.update A c C) := by
  classical
  ext y x
  simp only [productMatrix, Matrix.sub_apply]
  have hs (D : Matrix Bool Bool ℂ) :
      (∏ i, Function.update A c D i (y i) (x i)) =
        D (y c) (x c) * ∏ i ∈ Finset.univ.erase c, A i (y i) (x i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hs,hs,hs]
  simp [sub_mul]

noncomputable def raise : Matrix Bool Bool ℂ := Matrix.single true false 1
noncomputable def lower : Matrix Bool Bool ℂ := Matrix.single false true 1
noncomputable def z : Matrix Bool Bool ℂ := Matrix.diagonal (fun b => if b then -1 else 1)

theorem lower_raise_sub : lower*raise - raise*lower = z := by
  ext y x
  cases y <;> cases x <;> norm_num [lower,raise,z,Matrix.mul_apply,Matrix.single,Matrix.diagonal]

noncomputable def factors {n : ℕ} (a b : Fin n) (S : Finset (Fin n)) :
    Fin n → Matrix Bool Bool ℂ := fun i =>
  if i=a then raise else if i=b then lower else if i∈S then z else 1

noncomputable def maskedHop {n : ℕ} (a b : Fin n) (S : Finset (Fin n)) : QMatrix n :=
  productMatrix (factors a b S)

theorem factors_mul_path {n : ℕ} (a b c : Fin n) (S : Finset (Fin n))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) :
    (fun i => factors a c S i * factors c b ∅ i) =
      Function.update (factors a b S) c (lower*raise) ∧
    (fun i => factors c b ∅ i * factors a c S i) =
      Function.update (factors a b S) c (raise*lower) := by
  classical
  constructor <;> funext i
  all_goals
    by_cases hia : i=a
    · subst i; simp [factors,hab,hac,ha,Ne.symm hac]
    · by_cases hib : i=b
      · subst i; simp [factors,Ne.symm hab,hbc,hb,Ne.symm hbc]
      · by_cases hic : i=c
        · subst i; simp [factors,Ne.symm hac,Ne.symm hbc,hc]
        · simp [factors,hia,hib,hic,Function.update_of_ne hic]

theorem masked_bracket {n : ℕ} (a b c : Fin n) (S : Finset (Fin n))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) :
    ⁅maskedHop a c S,maskedHop c b ∅⁆ = maskedHop a b (insert c S) := by
  classical
  obtain ⟨h1,h2⟩ := factors_mul_path a b c S hab hac hbc ha hb hc
  change productMatrix (factors a c S)*productMatrix (factors c b ∅) -
    productMatrix (factors c b ∅)*productMatrix (factors a c S) = _
  rw [productMatrix_mul,productMatrix_mul,h1,h2,← productMatrix_sub_at,lower_raise_sub]
  congr 1
  funext i
  by_cases hic : i=c
  · subst i; simp [factors,Ne.symm hac,Ne.symm hbc]
  · simp [factors,Function.update_of_ne hic,hic]

/-- Every Z spectator mask is generated using only real Lie operations on hops. -/
theorem maskedHop_mem {n : ℕ} (L : LieSubalgebra ℝ (QMatrix n))
    (hhop : ∀ a b, a ≠ b → maskedHop a b ∅ ∈ L)
    (S : Finset (Fin n)) (a b : Fin n) (hab : a ≠ b) (ha : a ∉ S) (hb : b ∉ S) :
    maskedHop a b S ∈ L := by
  classical
  induction S using Finset.induction_on generalizing a b with
  | empty => exact hhop a b hab
  | @insert c S hc ih =>
    have hac : a ≠ c := fun h => ha (by simp [h])
    have hbc : b ≠ c := fun h => hb (by simp [h])
    have haS : a ∉ S := fun h => ha (Finset.mem_insert_of_mem h)
    have hbS : b ∉ S := fun h => hb (Finset.mem_insert_of_mem h)
    rw [← masked_bracket a b c S hab hac hbc haS hbS hc]
    exact L.lie_mem (ih a c hac haS hc) (hhop c b hbc.symm)


theorem productMatrix_update_apply {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ)
    (c : Fin n) (D : Matrix Bool Bool ℂ) (y x : Bits n) :
    productMatrix (Function.update A c D) y x =
      D (y c) (x c) * ∏ i ∈ Finset.univ.erase c, A i (y i) (x i) := by
  classical
  unfold productMatrix
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

theorem productMatrix_linear_at {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ)
    (c : Fin n) (B C : Matrix Bool Bool ℂ) (r s : ℝ) :
    productMatrix (Function.update A c (r • B+s • C)) =
      r • productMatrix (Function.update A c B) + s • productMatrix (Function.update A c C) := by
  ext y x
  simp only [productMatrix_update_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  ring

noncomputable def bitProjector (b : Bool) : Matrix Bool Bool ℂ := Matrix.single b b 1

theorem bitProjector_linear (b : Bool) : bitProjector b =
    (1/2 : ℝ) • (1 : Matrix Bool Bool ℂ) + (if b then (-1/2 : ℝ) else 1/2) • z := by
  ext y x
  cases b <;> cases y <;> cases x <;>
    norm_num [bitProjector,z,Matrix.single,Matrix.diagonal,Matrix.one_apply,Complex.real_smul]

noncomputable def projectedFactors {n : ℕ} (a b : Fin n) (S T : Finset (Fin n))
    (base : Bits n) : Fin n → Matrix Bool Bool ℂ := fun i =>
  if i=a then raise else if i=b then lower else if i∈T then bitProjector (base i)
    else if i∈S then z else 1

noncomputable def projectedHop {n : ℕ} (a b : Fin n) (S T : Finset (Fin n))
    (base : Bits n) : QMatrix n := productMatrix (projectedFactors a b S T base)

theorem projectedHop_insert {n : ℕ} (a b c : Fin n) (S T : Finset (Fin n))
    (base : Bits n) (hac : a ≠ c) (hbc : b ≠ c) (hcS : c ∉ S) (hcT : c ∉ T) :
    projectedHop a b S (insert c T) base =
      (1/2 : ℝ) • projectedHop a b S T base +
        (if base c then (-1/2 : ℝ) else 1/2) • projectedHop a b (insert c S) T base := by
  classical
  have hP : projectedFactors a b S (insert c T) base =
      Function.update (projectedFactors a b S T base) c (bitProjector (base c)) := by
    funext i
    by_cases h : i=c
    · subst i; simp [projectedFactors,Ne.symm hac,Ne.symm hbc]
    · simp [projectedFactors,h]
  have hI : Function.update (projectedFactors a b S T base) c 1 =
      projectedFactors a b S T base := by
    funext i
    by_cases h : i=c
    · subst i; simp [projectedFactors,Ne.symm hac,Ne.symm hbc,hcS,hcT]
    · simp [h]
  have hZ : Function.update (projectedFactors a b S T base) c z =
      projectedFactors a b (insert c S) T base := by
    funext i
    by_cases h : i=c
    · subst i; simp [projectedFactors,Ne.symm hac,Ne.symm hbc,hcT]
    · simp [projectedFactors,h]
  unfold projectedHop
  rw [hP,bitProjector_linear,productMatrix_linear_at,hI,hZ]

/-- Every prescribed spectator string is obtained by real linear combinations
of the generated Z-masked hops, with optional additional Z spectators. -/
theorem projectedHop_mem {n : ℕ} (L : LieSubalgebra ℝ (QMatrix n))
    (hhop : ∀ a b, a ≠ b → maskedHop a b ∅ ∈ L)
    (T : Finset (Fin n)) (a b : Fin n) (S : Finset (Fin n)) (base : Bits n)
    (hab : a ≠ b) (haS : a ∉ S) (hbS : b ∉ S)
    (haT : a ∉ T) (hbT : b ∉ T) (hST : Disjoint S T) :
    projectedHop a b S T base ∈ L := by
  classical
  induction T using Finset.induction_on generalizing S with
  | empty =>
    have he : projectedHop a b S ∅ base = maskedHop a b S := by
      unfold projectedHop maskedHop
      congr 1
    rw [he]
    exact maskedHop_mem L hhop S a b hab haS hbS
  | @insert c T hc ih =>
    have hac : a ≠ c := fun h => haT (by simp [h])
    have hbc : b ≠ c := fun h => hbT (by simp [h])
    have haT' : a ∉ T := fun h => haT (Finset.mem_insert_of_mem h)
    have hbT' : b ∉ T := fun h => hbT (Finset.mem_insert_of_mem h)
    have hcS : c ∉ S := fun h => Finset.disjoint_left.mp hST h (by simp)
    have hST' : Disjoint S T := hST.mono_right (Finset.subset_insert _ _)
    have hcST : Disjoint (insert c S) T := Finset.disjoint_insert_left.mpr ⟨hc,hST'⟩
    rw [projectedHop_insert a b c S T base hac hbc hcS hc]
    apply L.add_mem
    · exact L.smul_mem _ (ih S haS hbS haT' hbT' hST')
    · exact L.smul_mem _ (ih (insert c S) (by simp [hac,haS]) (by simp [hbc,hbS])
        haT' hbT' hcST)


theorem productMatrix_single {n : ℕ} (y x : Bits n) :
    productMatrix (fun i => Matrix.single (y i) (x i) (1 : ℂ)) = Matrix.single y x 1 := by
  classical
  ext u v
  by_cases hy : u=y
  · subst u
    by_cases hx : v=x
    · subst v; simp [productMatrix]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hx)]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact Matrix.single_apply_of_col_ne _ _ (Ne.symm hi) 1
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    rw [Matrix.single_apply_of_row_ne (Ne.symm hy)]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Matrix.single_apply_of_row_ne (Ne.symm hi) _ _ 1

/-- A fully prescribed spectator string produces a single exchange matrix unit,
which is zero on every other computational weight sector. -/
theorem projectedHop_single {n : ℕ} (a b : Fin n) (x y : Bits n)
    (hya : y a=true) (hxa : x a=false) (hyb : y b=false) (hxb : x b=true)
    (hout : ∀ i, i ≠ a → i ≠ b → y i=x i) :
    projectedHop a b ∅ ((Finset.univ.erase a).erase b) x = Matrix.single y x 1 := by
  classical
  rw [← productMatrix_single]
  unfold projectedHop
  congr 1
  funext i
  by_cases ha : i=a
  · subst i; simp [projectedFactors,raise,hya,hxa]
  · by_cases hb : i=b
    · subst i; simp [projectedFactors,lower,ha,hyb,hxb]
    · simp [projectedFactors,bitProjector,ha,hb,hout i ha hb]

theorem exchange_single_mem {n : ℕ} (L : LieSubalgebra ℝ (QMatrix n))
    (hhop : ∀ a b, a ≠ b → maskedHop a b ∅ ∈ L)
    (a b : Fin n) (hab : a ≠ b) (x y : Bits n)
    (hya : y a=true) (hxa : x a=false) (hyb : y b=false) (hxb : x b=true)
    (hout : ∀ i, i ≠ a → i ≠ b → y i=x i) : Matrix.single y x (1 : ℂ) ∈ L := by
  rw [← projectedHop_single a b x y hya hxa hyb hxb hout]
  exact projectedHop_mem L hhop _ a b ∅ x hab (by simp) (by simp)
    (by simp) (by simp) (by simp)

end AmplitudeNorm.ConditionalHopping
