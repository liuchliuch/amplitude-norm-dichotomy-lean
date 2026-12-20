import AmplitudeNorm.ExactSectorPreservation

namespace AmplitudeNorm.SelectedSectorWords
open CircuitTensor LiveWireNetwork PhysicalRestrictionClosure ExactSectorPreservation

/-- Computational occupation number. -/
def weight {n : ℕ} (x : Bits n) : ℕ := ∑ i, if x i then 1 else 0

theorem weight_reindex {n : ℕ} (e : Equiv.Perm (Fin n)) (x : Bits n) :
    weight (x ∘ e) = weight x := by
  exact e.bijective.sum_comp (fun i => if x i then 1 else 0)

theorem weight_split {m k : ℕ} (x : Bits (m+k)) :
    weight x = weight (x ∘ left m k) + weight (x ∘ right m k) := by
  exact Fin.sum_univ_add (fun i => if x i then 1 else 0)

theorem weight_placement {m k : ℕ} (p : Fin m ↪ Fin (m+k)) (x : Bits (m+k)) :
    weight x = weight (x ∘ p) + weight (x ∘ placementPermutation p ∘ right m k) := by
  rw [← weight_reindex (placementPermutation p) x,weight_split]
  congr 1
  congr 1
  funext i
  simp only [Function.comp_apply,placementPermutation_on]

/-- A matrix conserves a label if every nonzero transition keeps that label. -/
def Conserves {ι κ : Type*} (q : ι → κ) (M : Matrix ι ι ℂ) : Prop :=
  ∀ y x, M y x ≠ 0 → q y = q x

theorem conserves_mul {ι κ : Type*} [Fintype ι] (q : ι → κ) (A B : Matrix ι ι ℂ)
    (hA : Conserves q A) (hB : Conserves q B) : Conserves q (A*B) := by
  intro y x h
  by_contra hq
  apply h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z hz
  by_cases ha : A y z = 0
  · rw [ha,zero_mul]
  · have hb : B z x = 0 := by
      by_contra hb
      exact hq ((hA y z ha).trans (hB z x hb))
    rw [hb,mul_zero]

theorem conserves_one {ι κ : Type*} [DecidableEq ι] (q : ι → κ) : Conserves q (1 : Matrix ι ι ℂ) := by
  intro y x h
  by_cases he : y=x
  · rw [he]
  · exact (h (by simp [he])).elim

noncomputable def sector {n : ℕ} (q : Bits n → ℕ) (w : ℕ) : Finset (Bits n) :=
  Finset.univ.filter (fun x => q x = w)

theorem conserves_preserves {n : ℕ} (q : Bits n → ℕ) (w : ℕ) (M : QMatrix n)
    (hM : Conserves q M) : Preserves (sector q w) M := by
  classical
  intro y x hy hx
  by_contra h
  apply hy
  have he := hM y x h
  simpa [sector,he] using hx

theorem placed_weight {G : Library} {m k : ℕ} (T : Gadget G m m)
    (p : Fin m ↪ Fin (m+k)) (hT : Conserves weight T.matrix) :
    Conserves weight (Step.placed T p p).compile.matrix := by
  classical
  intro y x h
  rw [Step.compile_matrix,Step.placed_matrix] at h
  have ht : T.matrix (y ∘ p) (x ∘ p) ≠ 0 := left_ne_zero_of_mul h
  have hb : y ∘ placementPermutation p ∘ right m k = x ∘ placementPermutation p ∘ right m k := by
    by_contra hn
    simp [Matrix.one_apply,hn] at h
  rw [weight_placement p y,weight_placement p x,hT _ _ ht,hb]

theorem placed_parity {G : Library} {m k : ℕ} (T : Gadget G m m)
    (p : Fin m ↪ Fin (m+k)) (hT : Conserves (fun x => weight x % 2) T.matrix) :
    Conserves (fun x => weight x % 2) (Step.placed T p p).compile.matrix := by
  classical
  intro y x h
  rw [Step.compile_matrix,Step.placed_matrix] at h
  have ht : T.matrix (y ∘ p) (x ∘ p) ≠ 0 := left_ne_zero_of_mul h
  have hb : y ∘ placementPermutation p ∘ right m k = x ∘ placementPermutation p ∘ right m k := by
    by_contra hn
    simp [Matrix.one_apply,hn] at h
  change weight y % 2 = weight x % 2
  have he : weight (y ∘ p) % 2 = weight (x ∘ p) % 2 := hT _ _ ht
  rw [weight_placement p y,weight_placement p x,hb]
  omega

/-- Local physical letters with a scalar representative in the open identity neighborhood. -/
def Selected (G : Library) (T : Gadget G 2 2) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ c • T.matrix ∈ diagonalNeighborhood

theorem selected_parity {G : Library} (hG : ¬ G.HasForwardCoherence)
    (T : Gadget G 2 2) (hT : Selected G T) : Conserves (fun x => weight x % 2) T.matrix := by
  obtain ⟨c,hc,hn⟩ := hT
  intro y x h
  have he : parity2 y = parity2 x := by
    by_contra he
    exact h (parity_of_representative hG T c hn x y he)
  change weight y % 2 = weight x % 2
  simp only [weight,Fin.sum_univ_two]
  cases a : y 0 <;> cases b : y 1 <;> cases d : x 0 <;> cases e : x 1 <;>
    simp_all [parity2]

/-- Every word is an actual forward gadget. No limiting matrix is a letter. -/
noncomputable def word {G : Library} {n : ℕ} : List (Gadget G n n) → Gadget G n n
  | [] => GadgetNetwork.identity G n
  | T::ts => GadgetComposition.compose T (word ts)

theorem word_conserves {G : Library} {n : ℕ} (q : Bits n → ℕ)
    (ts : List (Gadget G n n)) (ht : ∀ T ∈ ts, Conserves q T.matrix) :
    Conserves q (word ts).matrix := by
  induction ts with
  | nil => simpa [word,GadgetNetwork.identity_matrix] using conserves_one q
  | cons T ts ih =>
    rw [word,GadgetComposition.compose_matrix]
    exact conserves_mul q _ _ (ih (fun U hU => ht U (List.mem_cons_of_mem T hU)))
      (ht T (List.mem_cons_self))

/-- Exact invariant-sector restriction of a physical word is in the physical monoid. -/
theorem word_restriction_mem {G : Library} {n : ℕ} (q : Bits n → ℕ) (w : ℕ)
    (ts : List (Gadget G n n)) (ht : ∀ T ∈ ts, Conserves q T.matrix) :
    restrict (sector q w) (word ts).matrix ∈ actualRestrictions G (sector q w) := by
  refine ⟨word ts,conserves_preserves q w _ (word_conserves q ts ht),1,one_ne_zero,?_⟩
  simp

structure Letter (G : Library) (k : ℕ) where
  gadget : Gadget G 2 2
  selected : Selected G gadget
  ports : Fin 2 ↪ Fin (2+k)

noncomputable def Letter.compile {G : Library} {k : ℕ} (L : Letter G k) : Gadget G (2+k) (2+k) :=
  (Step.placed L.gadget L.ports L.ports).compile

theorem Letter.parity {G : Library} (hG : ¬ G.HasForwardCoherence) {k : ℕ} (L : Letter G k) :
    Conserves (fun x => weight x % 2) L.compile.matrix :=
  placed_parity L.gadget L.ports (selected_parity hG L.gadget L.selected)

/-- The first branch is a property of the actual selected letters, not of their limits. -/
def AllSelectedWeight (G : Library) : Prop :=
  ∀ T : Gadget G 2 2, Selected G T → Conserves weight T.matrix

theorem Letter.weight {G : Library} (hW : AllSelectedWeight G) {k : ℕ} (L : Letter G k) :
    Conserves weight L.compile.matrix := placed_weight L.gadget L.ports (hW _ L.selected)

noncomputable def selectedWord {G : Library} {k : ℕ} (ls : List (Letter G k)) : Gadget G (2+k) (2+k) :=
  word (ls.map Letter.compile)

theorem selectedWord_parity {G : Library} (hG : ¬ G.HasForwardCoherence)
    {k : ℕ} (ls : List (Letter G k)) :
    Conserves (fun x => weight x % 2) (selectedWord ls).matrix := by
  apply word_conserves
  intro T hT
  obtain ⟨L,hL,rfl⟩ := List.mem_map.mp hT
  exact L.parity hG

theorem selectedWord_weight {G : Library} (hW : AllSelectedWeight G)
    {k : ℕ} (ls : List (Letter G k)) : Conserves weight (selectedWord ls).matrix := by
  apply word_conserves
  intro T hT
  obtain ⟨L,hL,rfl⟩ := List.mem_map.mp hT
  exact L.weight hW

noncomputable def sixWeight : Finset (Bits 6) := sector weight 3
noncomputable def sixOdd : Finset (Bits 6) := sector (fun x => weight x % 2) 1

theorem sixWeight_card : sixWeight.card = 20 := by decide
 theorem sixOdd_card : sixOdd.card = 32 := by decide

/-- All selected-gadget boundaries exactly preserve the 20-dimensional sector. -/
theorem sixWeight_word {G : Library} (hW : AllSelectedWeight G) (ls : List (Letter G 4)) :
    Preserves sixWeight (selectedWord ls).matrix :=
  conserves_preserves weight 3 _ (selectedWord_weight hW ls)

/-- All selected-gadget boundaries exactly preserve the 32-dimensional odd sector. -/
theorem sixOdd_word {G : Library} (hG : ¬ G.HasForwardCoherence) (ls : List (Letter G 4)) :
    Preserves sixOdd (selectedWord ls).matrix :=
  conserves_preserves (fun x => weight x % 2) 1 _ (selectedWord_parity hG ls)

end AmplitudeNorm.SelectedSectorWords
