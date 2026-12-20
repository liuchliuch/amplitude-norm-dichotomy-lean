import AmplitudeNorm.ComputationalReflectionOverlap

/-! Two arbitrary ordered bundles sharing exactly their leading coordinate. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflection
open CircuitTensor CircuitUnitarity CliffordPlacement

def overlapLeft (m n : ℕ) : Fin (m+1) ↪ Fin ((m+n)+1) where
  toFun := Fin.cases 0 (fun i => (left m n i).succ)
  inj' := by
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases (fun _ => rfl) (fun b h => ?_) j
      exact (Fin.succ_ne_zero (left m n b) h.symm).elim
    · refine Fin.cases (fun h => ?_) (fun b h => ?_) j
      · exact (Fin.succ_ne_zero (left m n a) h).elim
      · congr 1
        exact (left m n).injective (Fin.succ_injective _ h)

def overlapRight (m n : ℕ) : Fin (n+1) ↪ Fin ((m+n)+1) where
  toFun := Fin.cases 0 (fun i => (right m n i).succ)
  inj' := by
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases (fun _ => rfl) (fun b h => ?_) j
      exact (Fin.succ_ne_zero (right m n b) h.symm).elim
    · refine Fin.cases (fun h => ?_) (fun b h => ?_) j
      · exact (Fin.succ_ne_zero (right m n a) h).elim
      · congr 1
        exact (right m n).injective (Fin.succ_injective _ h)

@[simp] theorem overlapLeft_zero (m n : ℕ) : overlapLeft m n 0=0 := rfl
@[simp] theorem overlapRight_zero (m n : ℕ) : overlapRight m n 0=0 := rfl
@[simp] theorem overlapLeft_succ {m n : ℕ} (i : Fin m) :
    overlapLeft m n i.succ=(left m n i).succ := rfl
@[simp] theorem overlapRight_succ {m n : ℕ} (i : Fin n) :
    overlapRight m n i.succ=(right m n i).succ := rfl

 theorem overlap_left_coordinates {m n : ℕ} (b : Bool) (x : Bits m) (y : Bits n) :
    Fin.cons b (join x y) ∘ overlapLeft m n=Fin.cons b x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [Function.comp_def,join,left]

 theorem overlap_right_coordinates {m n : ℕ} (b : Bool) (x : Bits m) (y : Bits n) :
    Fin.cons b (join x y) ∘ overlapRight m n=Fin.cons b y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [Function.comp_def,join,right]

 theorem overlap_tail_disjoint {m n : ℕ} (i : Fin m) (j : Fin n) :
    overlapLeft m n i.succ ≠ overlapRight m n j.succ := by
  intro h
  have h' := Fin.succ_injective _ h
  exact Set.disjoint_left.mp (left_right_disjoint m n) ⟨i,rfl⟩ ⟨j,h'.symm⟩

 theorem overlapLeft_succ_outside_right {m n : ℕ} (i : Fin m) :
    overlapLeft m n i.succ ∉ Set.range (overlapRight m n) := by
  rintro ⟨j,hj⟩
  revert hj
  refine Fin.cases ?_ (fun j hj => ?_) j
  · intro h
    exact Fin.succ_ne_zero _ h.symm
  · exact overlap_tail_disjoint i j hj.symm

 theorem overlapRight_succ_outside_left {m n : ℕ} (j : Fin n) :
    overlapRight m n j.succ ∉ Set.range (overlapLeft m n) := by
  rintro ⟨i,hi⟩
  revert hi
  refine Fin.cases ?_ (fun i hi => ?_) i
  · intro h
    exact Fin.succ_ne_zero _ h.symm
  · exact overlap_tail_disjoint i j hi

 theorem overlapLeft_extend_right {m n : ℕ} (v : Bits (n+1)) :
    extendBits (overlapRight m n) v ∘ overlapLeft m n=Fin.cons (v 0) (fun _ => false) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change extendBits (overlapRight m n) v (overlapRight m n 0)=v 0
    exact extend_on _ _ _
  · exact extend_off _ _ _ (overlapLeft_succ_outside_right j)

 theorem overlapRight_extend_left {m n : ℕ} (v : Bits (m+1)) :
    extendBits (overlapLeft m n) v ∘ overlapRight m n=Fin.cons (v 0) (fun _ => false) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change extendBits (overlapLeft m n) v (overlapLeft m n 0)=v 0
    exact extend_on _ _ _
  · exact extend_off _ _ _ (overlapRight_succ_outside_left j)

 theorem translate_comp {k l : ℕ} (v x : Bits l) (p : Fin k → Fin l) :
    translate v x ∘ p=translate (v ∘ p) (x ∘ p) := rfl

 theorem translate_false {n : ℕ} (x : Bits n) : translate (fun _ => false) x=x := by
  ext i
  exact Bool.false_xor _

 theorem overlapLeft_after_right {m n : ℕ} (v : Bits (n+1))
    (b : Bool) (x : Bits m) (y : Bits n) :
    translate (extendBits (overlapRight m n) v) (Fin.cons b (join x y)) ∘ overlapLeft m n=
      Fin.cons (Bool.xor (v 0) b) x := by
  rw [translate_comp,overlapLeft_extend_right,overlap_left_coordinates,translate_cons,translate_false]

 theorem overlapRight_after_left {m n : ℕ} (v : Bits (m+1))
    (b : Bool) (x : Bits m) (y : Bits n) :
    translate (extendBits (overlapLeft m n) v) (Fin.cons b (join x y)) ∘ overlapRight m n=
      Fin.cons (Bool.xor (v 0) b) y := by
  rw [translate_comp,overlapRight_extend_left,overlap_right_coordinates,translate_cons,translate_false]

end AmplitudeNorm.ComputationalReflection
