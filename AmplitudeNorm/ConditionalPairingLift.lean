import AmplitudeNorm.ConditionalPairing

namespace AmplitudeNorm.ConditionalPairingLift
attribute [local instance 100] LieRing.ofAssociativeRing
open ConditionalHopping ConditionalPairing CircuitUnitarity PhysicalRestrictionClosure
open ConditionalSectorControl SelectedSectorWords CircuitTensor LiveWireNetwork

theorem pairing_entry (y x : Bits 2) :
    PairingMatrixAlgebra.pairing true y x = raise (y 0) (x 0) * raise (y 1) (x 1) := by
  simp [PairingMatrixAlgebra.pairing,GadgetTensor.matrixTensor,SharedRailBracket.unaryRaise,
    raise,Matrix.single_apply,funext_iff,Fin.forall_fin_one,CircuitTensor.left,CircuitTensor.right]

theorem maskedPair_lift {n : ℕ} (p : Fin 2 ↪ Fin n) :
    maskedPair (p 0) (p 1) ∅ = liftMatrix p (PairingMatrixAlgebra.pairing true) := by
  classical
  have hp : p 0 ≠ p 1 := p.injective.ne (by decide)
  ext y x
  rw [maskedPair,productMatrix,
    ProductMachineSemantics.product_split p (fun i b => pairFactors (p 0) (p 1) ∅ i (y i) b) x]
  have ho : ProductMachineSemantics.outsideProduct p
      (fun i b => pairFactors (p 0) (p 1) ∅ i (y i) b) x =
        if SameOutside p y x then (1 : ℂ) else 0 := by
    unfold ProductMachineSemantics.outsideProduct
    calc
      _ = ∏ i ∈ (Finset.univ.image p)ᶜ, (if y i=x i then (1 : ℂ) else 0) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hn : i ∉ Set.range p := by simpa using hi
        have h0 : i ≠ p 0 := fun h => hn ⟨0,h.symm⟩
        have h1 : i ≠ p 1 := fun h => hn ⟨1,h.symm⟩
        simp [pairFactors,h0,h1,Matrix.one_apply]
      _ = _ := by
        rw [Finset.prod_boole]
        congr 1
        simp [SameOutside]
  rw [ho]
  simp only [Fin.prod_univ_two]
  simp only [pairFactors,ite_true,hp,Ne.symm hp,ite_false,Finset.notMem_empty]
  rw [liftMatrix,pairing_entry]
  split_ifs <;> simp


theorem pairing_transpose : (PairingMatrixAlgebra.pairing true).transpose =
    PairingMatrixAlgebra.pairing false := by
  simp [PairingMatrixAlgebra.pairing,SharedRailBracket.unaryRaise,
    PairingMatrixAlgebra.matrixTensor_single,Matrix.transpose_single]

theorem lift_transpose {m n : ℕ} (p : Fin m ↪ Fin n) (M : QMatrix m) :
    (liftMatrix p M).transpose = liftMatrix p M.transpose := by
  ext y x
  simp only [liftMatrix,Matrix.transpose_apply]
  by_cases h : SameOutside p y x
  · simp [h,sameOutside_symm h]
  · have hn : ¬SameOutside p x y := fun hh => h (sameOutside_symm hh)
    simp [h,hn]

theorem lift_conserves_parity {m k : ℕ} (p : Fin m ↪ Fin (m+k))
    (M : QMatrix m) (hM : Conserves (fun x => weight x % 2) M) :
    Conserves (fun x => weight x % 2) (liftMatrix p M) := by
  classical
  intro y x h
  have ho : SameOutside p y x := by
    by_contra hn
    exact h (by simp [liftMatrix,hn])
  have ht : M (y ∘ p) (x ∘ p) ≠ 0 := by simpa [liftMatrix,ho] using h
  have hb : y ∘ placementPermutation p ∘ right m k = x ∘ placementPermutation p ∘ right m k := by
    funext i
    apply ho
    rintro ⟨j,hj⟩
    have he := (placementPermutation p).injective ((placementPermutation_on p j).trans hj)
    have hv := congrArg Fin.val he
    simp [left,right] at hv
    omega
  have hh := hM _ _ ht
  change weight (y ∘ p) % 2 = weight (x ∘ p) % 2 at hh
  change weight y % 2 = weight x % 2
  rw [weight_placement p y,weight_placement p x,hb]
  omega

theorem pairing_parity (v : Bool) : Conserves (fun x => weight x % 2) (PairingMatrixAlgebra.pairing v) := by
  intro y x h
  rw [PairingMatrixAlgebra.pairing,SharedRailBracket.unaryRaise,
    PairingMatrixAlgebra.matrixTensor_single] at h
  have hy : join (fun _ : Fin 1 => v) (fun _ : Fin 1 => v) = y := by
    by_contra hh
    exact h (Matrix.single_apply_of_row_ne hh _ _ _)
  have hx : join (fun _ : Fin 1 => !v) (fun _ : Fin 1 => !v) = x := by
    by_contra hh
    exact h (Matrix.single_apply_of_col_ne _ _ hh _)
  rw [←hy,←hx]
  cases v <;> decide

/-- Exact parity preservation permits algebraic masks to be restricted without
leakage. The physical premises remain literal placed generators. -/
theorem restriction_controls
    (L : LieSubalgebra ℝ (Matrix {i // i ∈ sixOdd} {i // i ∈ sixOdd} ℂ))
    (hh : ∀ p : Fin 2 ↪ Fin 6, restrict sixOdd (liftMatrix p (PhysicalHopping.hopping true)) ∈ L)
    (hp : ∀ p : Fin 2 ↪ Fin 6, ∀ v : Bool, restrict sixOdd (liftMatrix p (PairingMatrixAlgebra.pairing v)) ∈ L) :
    let P := restrictionPreimage sixOdd L
    (∀ a b : Fin 6, a ≠ b → maskedHop a b ∅ ∈ P) ∧
    (∀ a b : Fin 6, a ≠ b → maskedPair a b ∅ ∈ P) ∧
    (∀ a b : Fin 6, a ≠ b → (maskedPair a b ∅).transpose ∈ P) := by
  let P := restrictionPreimage sixOdd L
  have hop (a b : Fin 6) (hab : a ≠ b) : maskedHop a b ∅ ∈ P := by
    have he := maskedHop_lift (pairPorts a b hab)
    simp only [pairPorts_zero,pairPorts_one] at he
    rw [he]
    refine ⟨conserves_preserves _ _ _ ?_,hh _⟩
    intro y x ht
    exact congrArg (fun n : ℕ => n%2) (lift_conserves_weight (k := 4) _ _ hopping_conserves_weight y x ht)
  have pair (p : Fin 2 ↪ Fin 6) (v : Bool) : liftMatrix p (PairingMatrixAlgebra.pairing v) ∈ P :=
    ⟨conserves_preserves _ _ _ (lift_conserves_parity (k := 4) p _ (pairing_parity v)),hp p v⟩
  refine ⟨hop,?_,?_⟩
  · intro a b hab
    have he := maskedPair_lift (pairPorts a b hab)
    simp only [pairPorts_zero,pairPorts_one] at he
    rw [he]
    exact pair _ true
  · intro a b hab
    have he := maskedPair_lift (pairPorts a b hab)
    simp only [pairPorts_zero,pairPorts_one] at he
    rw [he,lift_transpose,pairing_transpose]
    exact pair _ false

end AmplitudeNorm.ConditionalPairingLift
