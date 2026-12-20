import AmplitudeNorm.ConditionalHopping
import AmplitudeNorm.ProductMachineSemantics

namespace AmplitudeNorm.ConditionalSectorControl
open ConditionalHopping CircuitUnitarity PhysicalRestrictionClosure
attribute [local instance 100] LieRing.ofAssociativeRing

theorem hopping_entry (y x : Bits 2) :
    PhysicalHopping.hopping true y x = raise (y 0) (x 0) * lower (y 1) (x 1) := by
  simp [PhysicalHopping.hopping,GadgetTensor.matrixTensor,SharedRailBracket.unaryRaise,
    raise,lower,Matrix.single_apply,funext_iff,Fin.forall_fin_one,CircuitTensor.left,CircuitTensor.right]

theorem maskedHop_lift {n : ℕ} (p : Fin 2 ↪ Fin n) :
    maskedHop (p 0) (p 1) ∅ = liftMatrix p (PhysicalHopping.hopping true) := by
  classical
  have hp : p 0 ≠ p 1 := p.injective.ne (by decide)
  ext y x
  rw [maskedHop,productMatrix,
    ProductMachineSemantics.product_split p (fun i b => factors (p 0) (p 1) ∅ i (y i) b) x]
  have ho : ProductMachineSemantics.outsideProduct p
      (fun i b => factors (p 0) (p 1) ∅ i (y i) b) x =
        if SameOutside p y x then (1 : ℂ) else 0 := by
    unfold ProductMachineSemantics.outsideProduct
    calc
      _ = ∏ i ∈ (Finset.univ.image p)ᶜ, (if y i=x i then (1 : ℂ) else 0) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hn : i ∉ Set.range p := by simpa using hi
        have h0 : i ≠ p 0 := fun h => hn ⟨0,h.symm⟩
        have h1 : i ≠ p 1 := fun h => hn ⟨1,h.symm⟩
        simp [factors,h0,h1,Matrix.one_apply]
      _ = _ := by
        rw [Finset.prod_boole]
        congr 1
        simp [SameOutside]
  rw [ho]
  simp only [Fin.prod_univ_two]
  simp only [factors,ite_true,hp,Ne.symm hp,ite_false,Finset.notMem_empty]
  rw [liftMatrix,hopping_entry]
  split_ifs <;> simp

theorem preserves_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) {A B : Matrix ι ι ℂ} (hA : Preserves s A) (hB : Preserves s B) :
    Preserves s (A+B) := by
  intro i j hi hj
  simp [hA i j hi hj,hB i j hi hj]

theorem preserves_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) {A B : Matrix ι ι ℂ} (hA : Preserves s A) (hB : Preserves s B) :
    Preserves s (A-B) := by
  intro i j hi hj
  simp [hA i j hi hj,hB i j hi hj]

/-- Pull a sector Lie algebra back along exact invariant restriction. This
permits full-matrix mask identities without assuming arbitrary compression is
an algebra homomorphism. -/
noncomputable def restrictionPreimage {n : ℕ} (s : Finset (Bits n))
    (L : LieSubalgebra ℝ (Matrix {i // i ∈ s} {i // i ∈ s} ℂ)) : LieSubalgebra ℝ (QMatrix n) where
  carrier := {M | Preserves s M ∧ restrict s M ∈ L}
  zero_mem' := ⟨by intro i j hi hj; rfl, by simpa [restrict] using L.zero_mem⟩
  add_mem' := by
    rintro A B ⟨hA,hAL⟩ ⟨hB,hBL⟩
    exact ⟨preserves_add s hA hB, L.add_mem hAL hBL⟩
  smul_mem' := by
    rintro r A ⟨hA,hAL⟩
    refine ⟨?_,L.smul_mem r hAL⟩
    intro i j hi hj
    simp [hA i j hi hj]
  lie_mem' := by
    rintro A B ⟨hA,hAL⟩ ⟨hB,hBL⟩
    refine ⟨preserves_sub s (preserves_mul s hA hB) (preserves_mul s hB hA),?_⟩
    change restrict s (A*B-B*A) ∈ L
    have he : restrict s (A*B-B*A) = restrict s (A*B)-restrict s (B*A) := rfl
    rw [he,restrict_mul s A B hB,restrict_mul s B A hA]
    exact L.lie_mem hAL hBL


def pairPorts {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Fin 2 ↪ Fin n where
  toFun := ![a,b]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

@[simp] theorem pairPorts_zero {n : ℕ} (a b : Fin n) (hab : a ≠ b) : pairPorts a b hab 0 = a := rfl
@[simp] theorem pairPorts_one {n : ℕ} (a b : Fin n) (hab : a ≠ b) : pairPorts a b hab 1 = b := rfl

open SelectedSectorWords LiveWireNetwork CircuitTensor in
theorem lift_conserves_weight {m k : ℕ} (p : Fin m ↪ Fin (m+k))
    (M : QMatrix m) (hM : Conserves weight M) : Conserves weight (liftMatrix p M) := by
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
  rw [weight_placement p y,weight_placement p x,hM _ _ ht,hb]

open SelectedSectorWords in
theorem hopping_conserves_weight : Conserves weight (PhysicalHopping.hopping true) := by
  intro y x h
  rw [hopping_entry] at h
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  have hy0 : y 0=true := by
    by_contra hh
    exact h1 (Matrix.single_apply_of_row_ne (Ne.symm hh) _ _ 1)
  have hx0 : x 0=false := by
    by_contra hh
    exact h1 (Matrix.single_apply_of_col_ne _ _ (Ne.symm hh) 1)
  have hy1 : y 1=false := by
    by_contra hh
    exact h2 (Matrix.single_apply_of_row_ne (Ne.symm hh) _ _ 1)
  have hx1 : x 1=true := by
    by_contra hh
    exact h2 (Matrix.single_apply_of_col_ne _ _ (Ne.symm hh) 1)
  simp only [weight,Fin.sum_univ_two,hy0,hy1,hx0,hx1]; rfl

open SelectedSectorWords in
theorem restricted_exchange_mem {k : ℕ} (w : ℕ)
    (L : LieSubalgebra ℝ (Matrix {i // i ∈ sector (weight (n := 2+k)) w}
      {i // i ∈ sector (weight (n := 2+k)) w} ℂ))
    (hh : ∀ p : Fin 2 ↪ Fin (2+k), restrict (sector weight w)
      (liftMatrix p (PhysicalHopping.hopping true)) ∈ L)
    (a b : Fin (2+k)) (hab : a ≠ b)
    (x y : {i // i ∈ sector (weight (n := 2+k)) w})
    (hya : y.val a=true) (hxa : x.val a=false)
    (hyb : y.val b=false) (hxb : x.val b=true)
    (hout : ∀ i, i ≠ a → i ≠ b → y.val i=x.val i) : Matrix.single y x (1 : ℂ) ∈ L := by
  let P := restrictionPreimage (sector weight w) L
  have hp : ∀ a b : Fin (2+k), a ≠ b → maskedHop a b ∅ ∈ P := by
    intro a b hab
    have hm := maskedHop_lift (pairPorts a b hab)
    simp only [pairPorts_zero,pairPorts_one] at hm
    rw [hm]
    exact ⟨conserves_preserves weight w _
      (lift_conserves_weight _ _ hopping_conserves_weight),hh _⟩
  have h := exchange_single_mem P hp a b hab x.val y.val hya hxa hyb hxb hout
  have he : restrict (sector weight w) (Matrix.single y.val x.val (1 : ℂ)) = Matrix.single y x 1 := by
    classical
    ext u v
    simp only [restrict_apply,Matrix.single_apply,Subtype.ext_iff]
  exact he ▸ h.2

end AmplitudeNorm.ConditionalSectorControl
