import AmplitudeNorm.OddProjectionSeed
import AmplitudeNorm.OddSupportTransfer

namespace AmplitudeNorm.OddProjectionOverlap
open CircuitTensor CircuitUnitarity LiveWireNetwork

 theorem outside_iff_bypass {m k : ℕ} (p : Fin m ↪ Fin (m+k)) (y x : Bits (m+k)) :
    SameOutside p y x ↔
      y ∘ placementPermutation p ∘ right m k = x ∘ placementPermutation p ∘ right m k := by
  constructor
  · intro h
    funext i
    apply h
    rintro ⟨j,hj⟩
    have he : left m k j = right m k i := (placementPermutation p).injective
      (by simpa only [placementPermutation_on, Function.comp_apply] using hj)
    exact Set.disjoint_left.mp (left_right_disjoint m k) ⟨j,he⟩ ⟨i,rfl⟩
  · intro h i hi
    obtain ⟨j,rfl⟩ := (placementPermutation p).surjective i
    revert hi
    refine Fin.addCases (fun j hi => ?_) (fun j hi => ?_) j
    · exact (hi ⟨j, (placementPermutation_on p j).symm⟩).elim
    · exact congrFun h j

noncomputable def place {G : Library} {m k : ℕ} (P : Gadget G m m)
    (p : Fin m ↪ Fin (m+k)) : Gadget G (m+k) (m+k) := (Step.placed P p p).compile

theorem place_matrix {G : Library} {m k : ℕ} (P : Gadget G m m)
    (p : Fin m ↪ Fin (m+k)) : (place P p).matrix = liftMatrix p P.matrix := by
  classical
  ext y x
  rw [place, Step.compile_matrix, Step.placed_matrix]
  simp only [Matrix.one_apply, liftMatrix, outside_iff_bypass]
  split_ifs <;> simp

theorem place_complement {G : Library} {m k : ℕ} (P B : Gadget G m m)
    (p : Fin m ↪ Fin (m+k)) (hB : B.matrix = 1-P.matrix) :
    (place B p).matrix = 1-(place P p).matrix := by
  classical
  rw [place_matrix,place_matrix,hB,← lift_one p]
  ext y x
  simp only [liftMatrix,Matrix.sub_apply]
  split_ifs <;> simp

/-- Four actual serial networks suffice; subtraction appears only in their matrix identities. -/
theorem exists_overlap_pair {G : Library} {n : ℕ}
    (P Q B D : Gadget G n n) (hB : B.matrix = 1-P.matrix) (hD : D.matrix = 1-Q.matrix)
    (i a b : Bits n) (hai : a ≠ i) (hbi : b ≠ i) (h : ℂ) (hh : h ≠ 0)
    (hPa : P.matrix a i = h) (hPb : P.matrix b i = 0)
    (hQa : Q.matrix a i = 0) (hQb : Q.matrix b i = h) :
    ∃ T : Gadget G n n, T.matrix a i ≠ 0 ∧ T.matrix b i ≠ 0 := by
  classical
  let α := (Q.matrix * P.matrix) a i
  let β := (Q.matrix * P.matrix) b i
  have h1 : ∀ x y, (GadgetComposition.compose P Q).matrix x y = (Q.matrix*P.matrix) x y := by
    intro x y; rw [GadgetComposition.compose_matrix]
  have h2 : (GadgetComposition.compose P D).matrix a i = h-α ∧
      (GadgetComposition.compose P D).matrix b i = -β := by
    simp [GadgetComposition.compose_matrix,hD,Matrix.sub_mul,hPa,hPb,α,β]
  have h3 : (GadgetComposition.compose B Q).matrix a i = -α ∧
      (GadgetComposition.compose B Q).matrix b i = h-β := by
    simp [GadgetComposition.compose_matrix,hB,Matrix.mul_sub,hQa,hQb,α,β]
  have h4 : (GadgetComposition.compose B D).matrix a i = α-h ∧
      (GadgetComposition.compose B D).matrix b i = β-h := by
    simp [GadgetComposition.compose_matrix,hB,hD,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.one_apply,hai,hbi,hPa,hPb,hQa,hQb,α,β]
    ring
  rcases OddResourceInverse.complementary_pairs h α β hh with he|he|he|he
  · exact ⟨GadgetComposition.compose P Q, by simpa [h1] using he⟩
  · exact ⟨GadgetComposition.compose P D, by simpa only [h2.1,h2.2] using he⟩
  · exact ⟨GadgetComposition.compose B Q, by simpa only [h3.1,h3.2] using he⟩
  · exact ⟨GadgetComposition.compose B D, by simpa only [h4.1,h4.2] using he⟩

def swapWire {m : ℕ} (j : Fin m) : Equiv.Perm (Fin (m+1)) :=
  Equiv.swap (left m 1 j) (right m 1 0)

theorem swapWire_left {m : ℕ} (j k : Fin m) :
    swapWire j (left m 1 k) = if k=j then right m 1 0 else left m 1 k := by
  classical
  by_cases hk : k=j
  · subst k; simp [swapWire]
  · rw [if_neg hk, swapWire, Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => hk ((left m 1).injective h)
    · intro h
      exact Set.disjoint_left.mp (left_right_disjoint m 1) ⟨k,rfl⟩ ⟨0,h.symm⟩

@[simp] theorem swapWire_right {m : ℕ} (j : Fin m) :
    swapWire j (right m 1 0) = left m 1 j := by simp [swapWire]

@[simp] theorem swapWire_twice {m : ℕ} (j : Fin m) (x : Bits (m+1)) :
    (x ∘ swapWire j) ∘ swapWire j = x := by funext i; simp [swapWire]

theorem join_swap_fixed {m : ℕ} (j : Fin m) (x : Bits m) :
    join x (fun _ => x j) ∘ swapWire j = join x (fun _ => x j) := by
  apply bits_ext
  · funext k
    simp only [Function.comp_apply, swapWire_left]
    split_ifs with hk
    · subst k; simp [join,left,right]
    · simp [join,left]
  · funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    simp only [join_right]
    change join x (fun _ => x j) (swapWire j (right m 1 0)) = x j
    rw [swapWire_right]
    simp [join,left]

theorem swapped_bypass {m : ℕ} (j : Fin m) (x y : Bits m) :
    (join y (fun _ => x j) ∘ swapWire j) ∘ right m 1 = fun _ => y j := by
  funext k
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  change join y (fun _ => x j) (swapWire j (right m 1 0)) = y j
  rw [swapWire_right]
  simp [join,left]

/-- Tensor a gadget with a literal bypass, without adding a gate. -/
noncomputable def bypass {G : Library} {m : ℕ} (P : Gadget G m m) : Gadget G (m+1) (m+1) :=
  GadgetTensor.tensor P (GadgetNetwork.identity G 1)

theorem bypass_entry {G : Library} {m : ℕ} (P : Gadget G m m) (y x : Bits (m+1)) :
    (bypass P).matrix y x = P.matrix (y ∘ left m 1) (x ∘ left m 1) *
      (if y ∘ right m 1 = x ∘ right m 1 then 1 else 0) := by
  classical
  rw [bypass,GadgetTensor.tensor_matrix,GadgetNetwork.identity_matrix]
  rfl

theorem bypass_complement {G : Library} {m : ℕ} (P B : Gadget G m m)
    (hB : B.matrix = 1-P.matrix) : (bypass B).matrix = 1-(bypass P).matrix := by
  classical
  ext y x
  simp only [Matrix.sub_apply, bypass_entry, hB, Matrix.one_apply, sub_mul, one_mul]
  have he : y=x ↔ y ∘ left m 1 = x ∘ left m 1 ∧ y ∘ right m 1 = x ∘ right m 1 := by
    constructor
    · intro h; subst y; exact ⟨rfl,rfl⟩
    · rintro ⟨hl,hr⟩; exact bits_ext hl hr
  split_ifs <;> simp_all

theorem reindex_complement {G : Library} {m : ℕ} (P B : Gadget G m m)
    (e : Equiv.Perm (Fin m)) (hB : B.matrix = 1-P.matrix) :
    (reindex B e e).matrix = 1-(reindex P e e).matrix := by
  classical
  ext y x
  rw [reindex_matrix,hB]
  simp only [Matrix.sub_apply,Matrix.one_apply,reindex_matrix]
  have he : y ∘ e = x ∘ e ↔ y=x := by
    constructor
    · intro h; funext i; obtain ⟨j,rfl⟩ := e.surjective i; exact congrFun h j
    · intro h; subst y; rfl
  simp only [he]

/-- An off-diagonal physical projector and its physical complement yield two odd outputs. -/
theorem exists_two_swapped_outputs {G : Library} {m : ℕ} (P B : Gadget G m m)
    (hB : B.matrix = 1-P.matrix) (x y : Bits m) (j : Fin m)
    (hj : y j ≠ x j) (hp : P.matrix y x ≠ 0) :
    ∃ T : Gadget G (m+1) (m+1),
      T.matrix (join y (fun _ => x j)) (join x (fun _ => x j)) ≠ 0 ∧
      T.matrix (join y (fun _ => x j) ∘ swapWire j) (join x (fun _ => x j)) ≠ 0 := by
  classical
  let i : Bits (m+1) := join x (fun _ => x j)
  let a : Bits (m+1) := join y (fun _ => x j)
  let b := a ∘ swapWire j
  have hi : i ∘ swapWire j = i := join_swap_fixed j x
  have hb : b ∘ swapWire j = a := swapWire_twice j a
  have hai : a ≠ i := by
    intro h
    have he := congrFun h (left m 1 j)
    exact hj (by simpa [a,i,join,left] using he)
  have hbi : b ≠ i := by
    intro h
    have he := congrArg (fun v => v ∘ swapWire j) h
    rw [hb,hi] at he
    exact hai he
  have hPa : (bypass P).matrix a i = P.matrix y x := by
    rw [bypass_entry]
    simp [a,i]
  have hPb : (bypass P).matrix b i = 0 := by
    rw [bypass_entry]
    have hn : b ∘ right m 1 ≠ i ∘ right m 1 := by
      rw [show b ∘ right m 1 = fun _ => y j from swapped_bypass j x y,
        show i ∘ right m 1 = fun _ => x j from join_right x _]
      exact fun h => hj (congrFun h 0)
    simp [hn]
  have hQa : (reindex (bypass P) (swapWire j) (swapWire j)).matrix a i = 0 := by
    rw [reindex_matrix,hi]
    exact hPb
  have hQb : (reindex (bypass P) (swapWire j) (swapWire j)).matrix b i = P.matrix y x := by
    rw [reindex_matrix,hi,hb]
    exact hPa
  exact exists_overlap_pair (bypass P) (reindex (bypass P) (swapWire j) (swapWire j))
    (bypass B) (reindex (bypass B) (swapWire j) (swapWire j))
    (bypass_complement P B hB) (reindex_complement _ _ _ (bypass_complement P B hB))
    i a b hai hbi _ hp hPa hPb hQa hQb

/-- Keep two ordered output ports, fixing all inputs and remaining outputs. -/
noncomputable def twoOutputState {G : Library} {m : ℕ} (T : Gadget G m m)
    (x base : Bits m) (e : Fin 2 ↪ Fin m) : Gadget G 0 2 where
  width := T.width
  circuit := T.circuit
  inputPorts := Function.Embedding.ofIsEmpty
  outputPorts := e.trans T.outputPorts
  initialBits := fillPorts T.inputPorts T.initialBits x
  finalBits := fillPorts T.outputPorts T.finalBits base

theorem twoOutputState_matrix {G : Library} {m : ℕ} (T : Gadget G m m)
    (x base : Bits m) (e : Fin 2 ↪ Fin m) (z : Bits 2) :
    (twoOutputState T x base e).matrix z Fin.elim0 = T.matrix (fillPorts e base z) x := by
  unfold twoOutputState Gadget.matrix
  rw [GadgetComposition.fill_nested]
  congr 1

def pairPorts {m : ℕ} (j : Fin m) : Fin 2 ↪ Fin (m+1) where
  toFun := ![left m 1 j, right m 1 0]
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact (Set.disjoint_left.mp (left_right_disjoint m 1) ⟨j,rfl⟩ ⟨0,h.symm⟩).elim
    · exact (Set.disjoint_left.mp (left_right_disjoint m 1) ⟨j,rfl⟩ ⟨0,h⟩).elim
    · rfl

@[simp] theorem pairPorts_zero {m : ℕ} (j : Fin m) : pairPorts j 0 = left m 1 j := rfl
@[simp] theorem pairPorts_one {m : ℕ} (j : Fin m) : pairPorts j 1 = right m 1 0 := rfl

theorem pair_original {m : ℕ} (j : Fin m) (x y : Bits m) :
    join y (fun _ : Fin 1 => x j) ∘ pairPorts j = ![y j,x j] := by
  funext i
  fin_cases i <;> simp [Function.comp_def,join,left,right]

theorem pair_swapped {m : ℕ} (j : Fin m) (x y : Bits m) :
    (join y (fun _ : Fin 1 => x j) ∘ swapWire j) ∘ pairPorts j = ![x j,y j] := by
  funext i
  fin_cases i
  · change join y (fun _ : Fin 1 => x j) (swapWire j (left m 1 j)) = x j
    rw [swapWire_left, if_pos rfl]
    simp [join,right]
  · simp only [Function.comp_apply,pairPorts_one,swapWire_right]
    simp [join,left]

theorem swap_sameOutside {m : ℕ} (j : Fin m) (a : Bits (m+1)) :
    SameOutside (pairPorts j) (a ∘ swapWire j) a := by
  intro i hi
  have hq : i ≠ left m 1 j := fun h => hi ⟨0,h.symm⟩
  have hf : i ≠ right m 1 0 := fun h => hi ⟨1,h.symm⟩
  simp only [Function.comp_apply,swapWire,Equiv.swap_apply_of_ne_of_ne hq hf]

/-- A literal physical odd seed, obtained from one nonzero off-diagonal entry. -/
theorem exists_odd_seed_of_projector {G : Library} {m : ℕ} (P B : Gadget G m m)
    (hB : B.matrix = 1-P.matrix) (x y : Bits m) (j : Fin m)
    (hj : y j ≠ x j) (hp : P.matrix y x ≠ 0) :
    ∃ S : Gadget G 0 2, S.matrix ![false,true] Fin.elim0 ≠ 0 ∧
      S.matrix ![true,false] Fin.elim0 ≠ 0 := by
  classical
  obtain ⟨T,ha,hb⟩ := exists_two_swapped_outputs P B hB x y j hj hp
  let i : Bits (m+1) := join x (fun _ => x j)
  let a : Bits (m+1) := join y (fun _ => x j)
  let S := twoOutputState T i a (pairPorts j)
  have hsa : S.matrix ![y j,x j] Fin.elim0 ≠ 0 := by
    rw [twoOutputState_matrix,← pair_original j x y,fill_recover _ _ _ (fun _ _ => rfl)]
    exact ha
  have hsb : S.matrix ![x j,y j] Fin.elim0 ≠ 0 := by
    rw [twoOutputState_matrix,← pair_swapped j x y,
      fill_recover _ _ _ (swap_sameOutside j a)]
    exact hb
  refine ⟨S,?_⟩
  cases hy : y j <;> cases hx : x j <;> simp_all

end AmplitudeNorm.OddProjectionOverlap
