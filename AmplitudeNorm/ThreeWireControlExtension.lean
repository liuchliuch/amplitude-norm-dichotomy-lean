import AmplitudeNorm.ThreeWireControlExtensionMasks
import AmplitudeNorm.RealComplexControlIntegration
import AmplitudeNorm.CoherentControlBranches

/-! Three-wire full control implies full six-wire control by legal placements and
proved Lie operations. The three-wire control premise is explicit, not asserted here. -/
namespace AmplitudeNorm.ThreeWireControlExtension
open ThreeWireControlExtensionMasks ConditionalHopping CircuitUnitarity PhysicalFlowClosure
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Full real traceless control in complex coordinates. This says nothing about
whether the individual physical approximating words themselves are real. -/
def RealControl {n : ℕ} (L : LieSubalgebra ℝ (QMatrix n)) : Prop :=
  ∀ M : QMatrix n, Matrix.trace M = 0 → (∀ y x, (M y x).im = 0) → M ∈ L

def ComplexControl {n : ℕ} (L : LieSubalgebra ℝ (QMatrix n)) : Prop :=
  ∀ M : QMatrix n, Matrix.trace M = 0 → M ∈ L

/-- Tensor-product formula for an arbitrary legal ordered placement. -/
theorem product_lift {m n : ℕ} (p : Fin m ↪ Fin n)
    (A : Fin n → Matrix Bool Bool ℂ) (B : Fin m → Matrix Bool Bool ℂ)
    (hon : ∀ j, A (p j) = B j) (hoff : ∀ i, i ∉ Set.range p → A i=1) :
    liftMatrix p (productMatrix B) = productMatrix A := by
  classical
  ext y x
  rw [productMatrix,ProductMachineSemantics.product_split p (fun i b => A i (y i) b) x]
  have ho : ProductMachineSemantics.outsideProduct p (fun i b => A i (y i) b) x =
      if SameOutside p y x then (1 : ℂ) else 0 := by
    unfold ProductMachineSemantics.outsideProduct
    calc
      _ = ∏ i ∈ (Finset.univ.image p)ᶜ, (if y i=x i then (1 : ℂ) else 0) := by
        apply Finset.prod_congr rfl
        intro i hi
        change A i (y i) (x i) = _
        rw [hoff i (by simpa using hi),Matrix.one_apply]
      _ = _ := by rw [Finset.prod_boole]; congr 1; simp [SameOutside]
  rw [ho]
  simp only [hon]
  simp only [liftMatrix,productMatrix,Function.comp_apply]
  split_ifs <;> simp

theorem lift_flip {m n : ℕ} (p : Fin m ↪ Fin n) (a : Fin m) (v : Bool) :
    liftMatrix p (maskedFlip a ∅ v) = maskedFlip (p a) ∅ v := by
  apply product_lift
  · intro j; simp [flipFactors,p.injective.eq_iff]
  · intro i hi
    have hn : i ≠ p a := fun h => hi ⟨a,h.symm⟩
    simp [flipFactors,hn]

theorem lift_zz {m n : ℕ} (p : Fin m ↪ Fin n) (a c : Fin m) :
    liftMatrix p (zz a c) = zz (p a) (p c) := by
  apply product_lift
  · intro j; simp [zzFactors,p.injective.eq_iff]
  · intro i hi
    have ha : i ≠ p a := fun h => hi ⟨a,h.symm⟩
    have hc : i ≠ p c := fun h => hi ⟨c,h.symm⟩
    simp [zzFactors,ha,hc]

/-- A completely explicit ordered three-port embedding. -/
def triplePorts (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ Fin 6 where
  toFun := ![a,b,c]
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

@[simp] theorem triplePorts_zero (a b c : Fin 6) (hab hac hbc) : triplePorts a b c hab hac hbc 0=a := rfl
@[simp] theorem triplePorts_one (a b c : Fin 6) (hab hac hbc) : triplePorts a b c hab hac hbc 1=b := rfl

theorem exists_third (a b : Fin 6) : ∃ c : Fin 6, a ≠ c ∧ b ≠ c := by
  revert a b
  decide

theorem exists_other (a : Fin 6) : ∃ b : Fin 6, a ≠ b := by
  revert a
  decide

theorem flip3_trace (v : Bool) : Matrix.trace (maskedFlip (0 : Fin 3) ∅ v) = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  change (∏ i, flipFactors (0 : Fin 3) ∅ v i (x i) (x i)) = 0
  apply Finset.prod_eq_zero (i := 0) (Finset.mem_univ _)
  cases v <;> cases hx : x 0 <;> simp [flipFactors,transition,hx,Matrix.single_apply]

theorem flip3_real (v : Bool) (y x : Bits 3) : (maskedFlip (0 : Fin 3) ∅ v y x).im = 0 := by
  simp only [maskedFlip,productMatrix,Fin.prod_univ_succ,Fin.prod_univ_zero]
  simp only [flipFactors,Finset.notMem_empty,ite_false]
  cases v <;> cases h0 : y 0 <;> cases h1 : x 0 <;>
    simp [transition,Matrix.single_apply,Matrix.one_apply,h0,h1] <;> split_ifs <;> simp_all

theorem zz3_trace : Matrix.trace (zz (0 : Fin 3) 1) = 0 := by
  change (∑ x : Bits 3, _) = 0
  rw [CompactUnary.sum_bits_cons,CompactUnary.sum_bits_cons,
    CompactUnary.sum_bits_cons,CompactUnary.sum_bits_cons,
    CompactUnary.sum_bits_cons,CompactUnary.sum_bits_cons,
    CompactUnary.sum_bits_cons]
  norm_num [zz,productMatrix,zzFactors,z,Fin.prod_univ_succ,Matrix.diagonal,Matrix.one_apply]

theorem zz3_real (y x : Bits 3) : (zz (0 : Fin 3) 1 y x).im = 0 := by
  simp [zz,productMatrix,zzFactors,z,Fin.prod_univ_succ,Matrix.diagonal,Matrix.one_apply] <;> split_ifs <;> simp_all

/-- Pure placement/Lie extension, reusable for the actual or one consistently framed
physical algebra. All three-wire inputs are traceless and real. -/
theorem real_units_six (L3 : LieSubalgebra ℝ (QMatrix 3)) (L6 : LieSubalgebra ℝ (QMatrix 6))
    (h3 : RealControl L3)
    (hlift : ∀ (p : Fin 3 ↪ Fin 6) (X : QMatrix 3), X ∈ L3 → liftMatrix p X ∈ L6)
    (y x : Bits 6) (hyx : y ≠ x) : Matrix.single y x (1 : ℂ) ∈ L6 := by
  apply all_units L6 _ _ y x hyx
  · intro a v
    obtain ⟨b,hab⟩ := exists_other a
    obtain ⟨c,hac,hbc⟩ := exists_third a b
    have h := hlift (triplePorts a b c hab hac hbc) _ (h3 _ (flip3_trace v) (flip3_real v))
    simpa only [lift_flip,triplePorts_zero] using h
  · intro a b hab
    obtain ⟨c,hac,hbc⟩ := exists_third a b
    have h := hlift (triplePorts a b c hab hac hbc) _ (h3 _ zz3_trace zz3_real)
    simpa only [lift_zz,triplePorts_zero,triplePorts_one] using h

/-- Actual forward physical generators, with no extra physical gate operation. -/
theorem physical_real_units {G : Library} (h3 : RealControl (physicalLie G 3))
    (y x : Bits 6) (hyx : y ≠ x) : Matrix.single y x (1 : ℂ) ∈ physicalLie G 6 :=
  real_units_six _ _ h3 (fun p X hX => lift_generator (k := 3) p hX) y x hyx

/-- A common unary diagonal frame is retained, not chosen independently at each arity. -/
theorem framed_lift (D : DiagonalUnaryFrame) {G : Library} {m k : ℕ}
    (p : Fin m ↪ Fin (m+k)) {X : QMatrix m} (hX : X ∈ FramedPhysicalPairing.framedLie D G m) :
    liftMatrix p X ∈ FramedPhysicalPairing.framedLie D G (m+k) := by
  obtain ⟨Y,hY,rfl⟩ := hX
  exact ⟨liftMatrix p Y,lift_generator p hY,D.conjugate_lift p Y⟩

theorem framed_real_units (D : DiagonalUnaryFrame) {G : Library}
    (h3 : RealControl (FramedPhysicalPairing.framedLie D G 3))
    (y x : Bits 6) (hyx : y ≠ x) : Matrix.single y x (1 : ℂ) ∈ FramedPhysicalPairing.framedLie D G 6 :=
  real_units_six _ _ h3 (fun p X hX => framed_lift D (k := 3) p hX) y x hyx

end AmplitudeNorm.ThreeWireControlExtension
