import AmplitudeNorm.ConditionalSectorControl
import AmplitudeNorm.FramedSectorControl

namespace AmplitudeNorm.ConditionalPairing
open ConditionalHopping
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable def pairFactors {n : ℕ} (a b : Fin n) (S : Finset (Fin n)) :
    Fin n → Matrix Bool Bool ℂ := fun i =>
  if i=a then raise else if i=b then raise else if i∈S then z else 1

noncomputable def maskedPair {n : ℕ} (a b : Fin n) (S : Finset (Fin n)) : QMatrix n :=
  productMatrix (pairFactors a b S)

theorem factors_mul_path {n : ℕ} (a b c : Fin n) (S : Finset (Fin n))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) :
    (fun i => factors a c S i * pairFactors c b ∅ i) =
      Function.update (pairFactors a b S) c (lower*raise) ∧
    (fun i => pairFactors c b ∅ i * factors a c S i) =
      Function.update (pairFactors a b S) c (raise*lower) := by
  classical
  constructor <;> funext i
  all_goals
    by_cases hia : i=a
    · subst i; simp [factors,pairFactors,hab,hac,ha,Ne.symm hac]
    · by_cases hib : i=b
      · subst i; simp [factors,pairFactors,Ne.symm hab,hbc,hb,Ne.symm hbc]
      · by_cases hic : i=c
        · subst i; simp [factors,pairFactors,Ne.symm hac,Ne.symm hbc,hc]
        · simp [factors,pairFactors,hia,hib,hic,Function.update_of_ne hic]

theorem masked_bracket {n : ℕ} (a b c : Fin n) (S : Finset (Fin n))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) :
    ⁅maskedHop a c S,maskedPair c b ∅⁆ = maskedPair a b (insert c S) := by
  classical
  obtain ⟨h1,h2⟩ := factors_mul_path a b c S hab hac hbc ha hb hc
  change productMatrix (factors a c S)*productMatrix (pairFactors c b ∅) -
    productMatrix (pairFactors c b ∅)*productMatrix (factors a c S) = _
  rw [productMatrix_mul,productMatrix_mul,h1,h2,← productMatrix_sub_at,lower_raise_sub]
  congr 1
  funext i
  by_cases hic : i=c
  · subst i; simp [pairFactors,Ne.symm hac,Ne.symm hbc]
  · simp [pairFactors,Function.update_of_ne hic,hic]

theorem maskedPair_mem {n : ℕ} (L : LieSubalgebra ℝ (QMatrix n))
    (hhop : ∀ a b, a ≠ b → maskedHop a b ∅ ∈ L)
    (hpair : ∀ a b, a ≠ b → maskedPair a b ∅ ∈ L)
    (S : Finset (Fin n)) (a b : Fin n) (hab : a ≠ b) (ha : a ∉ S) (hb : b ∉ S) :
    maskedPair a b S ∈ L := by
  classical
  by_cases he : S=∅
  · subst S; exact hpair a b hab
  obtain ⟨c,hc⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have hac : a ≠ c := fun h => ha (h ▸ hc)
  have hbc : b ≠ c := fun h => hb (h ▸ hc)
  rw [← Finset.insert_erase hc,← masked_bracket a b c (S.erase c) hab hac hbc
    (fun h => ha (Finset.mem_of_mem_erase h)) (fun h => hb (Finset.mem_of_mem_erase h)) (by simp)]
  exact L.lie_mem (maskedHop_mem L hhop _ a c hac
    (fun h => ha (Finset.mem_of_mem_erase h)) (by simp)) (hpair c b hbc.symm)

noncomputable def projectedPairFactors {n : ℕ} (a b : Fin n) (S T : Finset (Fin n))
    (base : Bits n) : Fin n → Matrix Bool Bool ℂ := fun i =>
  if i=a then raise else if i=b then raise else if i∈T then bitProjector (base i)
    else if i∈S then z else 1

noncomputable def projectedPair {n : ℕ} (a b : Fin n) (S T : Finset (Fin n))
    (base : Bits n) : QMatrix n := productMatrix (projectedPairFactors a b S T base)

theorem projectedPair_insert {n : ℕ} (a b c : Fin n) (S T : Finset (Fin n))
    (base : Bits n) (hac : a ≠ c) (hbc : b ≠ c) (hcS : c ∉ S) (hcT : c ∉ T) :
    projectedPair a b S (insert c T) base =
      (1/2 : ℝ) • projectedPair a b S T base +
        (if base c then (-1/2 : ℝ) else 1/2) • projectedPair a b (insert c S) T base := by
  classical
  have hP : projectedPairFactors a b S (insert c T) base =
      Function.update (projectedPairFactors a b S T base) c (bitProjector (base c)) := by
    funext i
    by_cases h : i=c
    · subst i; simp [projectedPairFactors,Ne.symm hac,Ne.symm hbc]
    · simp [projectedPairFactors,h]
  have hI : Function.update (projectedPairFactors a b S T base) c 1 =
      projectedPairFactors a b S T base := by
    funext i
    by_cases h : i=c
    · subst i; simp [projectedPairFactors,Ne.symm hac,Ne.symm hbc,hcS,hcT]
    · simp [h]
  have hZ : Function.update (projectedPairFactors a b S T base) c z =
      projectedPairFactors a b (insert c S) T base := by
    funext i
    by_cases h : i=c
    · subst i; simp [projectedPairFactors,Ne.symm hac,Ne.symm hbc,hcT]
    · simp [projectedPairFactors,h]
  unfold projectedPair
  rw [hP,bitProjector_linear,productMatrix_linear_at,hI,hZ]

/-- Every prescribed spectator string is obtained by real linear combinations
of the generated Z-masked hops, with optional additional Z spectators. -/
theorem projectedPair_mem {n : ℕ} (L : LieSubalgebra ℝ (QMatrix n))
    (hhop : ∀ a b, a ≠ b → maskedHop a b ∅ ∈ L)
    (hpair : ∀ a b, a ≠ b → maskedPair a b ∅ ∈ L)
    (T : Finset (Fin n)) (a b : Fin n) (S : Finset (Fin n)) (base : Bits n)
    (hab : a ≠ b) (haS : a ∉ S) (hbS : b ∉ S)
    (haT : a ∉ T) (hbT : b ∉ T) (hST : Disjoint S T) :
    projectedPair a b S T base ∈ L := by
  classical
  induction T using Finset.induction_on generalizing S with
  | empty =>
    have he : projectedPair a b S ∅ base = maskedPair a b S := by
      unfold projectedPair maskedPair
      congr 1
    rw [he]
    exact maskedPair_mem L hhop hpair S a b hab haS hbS
  | @insert c T hc ih =>
    have hac : a ≠ c := fun h => haT (by simp [h])
    have hbc : b ≠ c := fun h => hbT (by simp [h])
    have haT' : a ∉ T := fun h => haT (Finset.mem_insert_of_mem h)
    have hbT' : b ∉ T := fun h => hbT (Finset.mem_insert_of_mem h)
    have hcS : c ∉ S := fun h => Finset.disjoint_left.mp hST h (by simp)
    have hST' : Disjoint S T := hST.mono_right (Finset.subset_insert _ _)
    have hcST : Disjoint (insert c S) T := Finset.disjoint_insert_left.mpr ⟨hc,hST'⟩
    rw [projectedPair_insert a b c S T base hac hbc hcS hc]
    apply L.add_mem
    · exact L.smul_mem _ (ih S haS hbS haT' hbT' hST')
    · exact L.smul_mem _ (ih (insert c S) (by simp [hac,haS]) (by simp [hbc,hbS])
        haT' hbT' hcST)


theorem projectedPair_single {n : ℕ} (a b : Fin n) (x y : Bits n)
    (hya : y a=true) (hxa : x a=false) (hyb : y b=true) (hxb : x b=false)
    (hout : ∀ i, i ≠ a → i ≠ b → y i=x i) :
    projectedPair a b ∅ ((Finset.univ.erase a).erase b) x = Matrix.single y x 1 := by
  classical
  rw [← productMatrix_single]
  unfold projectedPair
  congr 1
  funext i
  by_cases ha : i=a
  · subst i; simp [projectedPairFactors,raise,hya,hxa]
  · by_cases hb : i=b
    · subst i; simp [projectedPairFactors,raise,ha,hyb,hxb]
    · simp [projectedPairFactors,bitProjector,ha,hb,hout i ha hb]

theorem raising_pair_single_mem {n : ℕ} (L : LieSubalgebra ℝ (QMatrix n))
    (hhop : ∀ a b, a ≠ b → maskedHop a b ∅ ∈ L)
    (hpair : ∀ a b, a ≠ b → maskedPair a b ∅ ∈ L)
    (a b : Fin n) (hab : a ≠ b) (x y : Bits n)
    (hya : y a=true) (hxa : x a=false) (hyb : y b=true) (hxb : x b=false)
    (hout : ∀ i, i ≠ a → i ≠ b → y i=x i) : Matrix.single y x (1 : ℂ) ∈ L := by
  rw [← projectedPair_single a b x y hya hxa hyb hxb hout]
  exact projectedPair_mem L hhop hpair _ a b ∅ x hab (by simp) (by simp)
    (by simp) (by simp) (by simp)


noncomputable def transposePreimage {n : ℕ} (L : LieSubalgebra ℝ (QMatrix n)) :
    LieSubalgebra ℝ (QMatrix n) where
  carrier := {M | M.transpose ∈ L}
  zero_mem' := by simpa using L.zero_mem
  add_mem' := by intro A B hA hB; simpa using L.add_mem hA hB
  smul_mem' := by intro r A hA; simpa using L.smul_mem r hA
  lie_mem' := by
    intro A B hA hB
    change (A*B-B*A).transpose ∈ L
    rw [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul]
    exact L.lie_mem hB hA

theorem hop_transpose {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (maskedHop a b ∅).transpose = maskedHop b a ∅ := by
  classical
  ext y x
  change (∏ i, factors a b ∅ i (x i) (y i)) = ∏ i, factors b a ∅ i (y i) (x i)
  apply Finset.prod_congr rfl
  intro i hi
  by_cases ha : i=a
  · subst i; simp [factors,hab,hab.symm,raise,lower,Matrix.single_apply,and_comm]
  · by_cases hb : i=b
    · subst i; simp [factors,hab,hab.symm,raise,lower,Matrix.single_apply,and_comm]
    · simp [factors,ha,hb,Matrix.one_apply,eq_comm]

/-- Both orientations require both original pairing controls. Transposition
here transports an algebraic proof; it is not a physical operation. -/
theorem lowering_pair_single_mem {n : ℕ} (L : LieSubalgebra ℝ (QMatrix n))
    (hhop : ∀ a b, a ≠ b → maskedHop a b ∅ ∈ L)
    (hpair : ∀ a b, a ≠ b → (maskedPair a b ∅).transpose ∈ L)
    (a b : Fin n) (hab : a ≠ b) (x y : Bits n)
    (hya : y a=false) (hxa : x a=true) (hyb : y b=false) (hxb : x b=true)
    (hout : ∀ i, i ≠ a → i ≠ b → y i=x i) : Matrix.single y x (1 : ℂ) ∈ L := by
  let P := transposePreimage L
  have hh : ∀ a b, a ≠ b → maskedHop a b ∅ ∈ P := by
    intro a b hab
    change (maskedHop a b ∅).transpose ∈ L
    rw [hop_transpose a b hab]
    exact hhop b a hab.symm
  have hp : ∀ a b, a ≠ b → maskedPair a b ∅ ∈ P := hpair
  have he := raising_pair_single_mem P hh hp a b hab y x hxa hya hxb hyb
    (fun i hi hj => (hout i hi hj).symm)
  change (Matrix.single x y (1 : ℂ)).transpose ∈ L at he
  simpa using he

end AmplitudeNorm.ConditionalPairing
