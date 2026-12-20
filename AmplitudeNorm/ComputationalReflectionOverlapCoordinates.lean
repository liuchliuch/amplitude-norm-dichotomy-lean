import AmplitudeNorm.ComputationalReflectionOverlapCoefficients

/-! Boundary permutations move an arbitrary coordinate into the shared head,
and independent coordinate ratios reconstruct the full tensor coefficient. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflection
open CircuitTensor CircuitUnitarity CliffordPlacement FilteredCircuitProbabilities
open scoped BigOperators

 theorem circuit_translation_even_any {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (U : Circuit (DaggerLibrary.library G) n) (i : Fin n) (v : Bits n)
    (hv : WeightedTranslation (U.eval*basisZ i*U.eval.conjTranspose) v) : parity v=false := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have he : n+1=1+n := Nat.add_comm n 1
    revert U i v
    rw [he]
    intro U i v hv
    apply physical_translation_even hcoh hf hn (unitaryProjector (circuitGadget U) i false) v
    rw [unitaryProjector_reflection _ (by simpa using circuit_right_unitary U) i,circuitGadget_matrix]
    exact hv

 theorem extend_swap {n : ℕ} (j : Fin (n+1)) (v : Bits (n+1)) :
    extendBits (Equiv.swap 0 j).toEmbedding v=v ∘ Equiv.swap 0 j := by
  ext i
  have he : i=(Equiv.swap 0 j) ((Equiv.swap 0 j) i) := by simp
  conv_lhs => rw [he]
  exact extend_on (Equiv.swap 0 j).toEmbedding v ((Equiv.swap 0 j) i)

 theorem cons_tail_eq_update {n : ℕ} (x : Bits (n+1)) (b : Bool) :
    Fin.cons b (Fin.tail x)=Function.update x 0 b := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Fin.succ_ne_zero]
    rfl

 theorem head_swap_update {n : ℕ} (j : Fin (n+1)) (x : Bits (n+1)) (b : Bool) :
    Fin.cons b (Fin.tail (x ∘ Equiv.swap 0 j)) ∘ Equiv.swap 0 j=Function.update x j b := by
  rw [cons_tail_eq_update]
  ext k
  by_cases hk : k=j
  · subst k
    simp
  · have hσ : Equiv.swap 0 j k ≠ 0 := by
      intro h
      apply hk
      apply (Equiv.swap 0 j).injective
      simpa using h
    simp [Function.comp_def,Function.update_of_ne hσ,Function.update_of_ne hk]

 theorem placed_swap_coefficients {G : Library} {n : ℕ}
    (U : Circuit (DaggerLibrary.library G) (n+1)) (i j : Fin (n+1))
    (v : Bits (n+1)) (f : Bits (n+1) → ℂ)
    (he : ∀ y x, (U.eval*basisZ i*U.eval.conjTranspose) y x=if y=translate v x then f x else 0) :
    ∀ y x, ((embed (Equiv.swap 0 j).toEmbedding U).eval*basisZ ((Equiv.swap 0 j) i)*
      (embed (Equiv.swap 0 j).toEmbedding U).eval.conjTranspose) y x=
        if y=translate (v ∘ Equiv.swap 0 j) x then f (x ∘ Equiv.swap 0 j) else 0 := by
  intro y x
  have hm := congrArg (fun M : QMatrix (n+1) => M y x)
    (embed_reflection (Equiv.swap 0 j).toEmbedding U i)
  have hc := lift_translation_coefficients (Equiv.swap 0 j).toEmbedding
    (U.eval*basisZ i*U.eval.conjTranspose) v f he y x
  rw [extend_swap] at hc
  exact hm.trans hc


/-- Full-coordinate version of the actual changed-head factorization. -/
theorem changed_coordinate_ratio {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (U : Circuit (DaggerLibrary.library G) (n+1)) (i j : Fin (n+1))
    (v : Bits (n+1)) (f : Bits (n+1) → ℂ) (hfm : ∀ x, Complex.normSq (f x)=1)
    (he : ∀ y x, (U.eval*basisZ i*U.eval.conjTranspose) y x=if y=translate v x then f x else 0)
    (hj : v j=true) :
    ∃ r : ℂ, Complex.normSq r=1 ∧ ∀ x, f (Function.update x j true)=r*f (Function.update x j false) := by
  let U' := embed (Equiv.swap 0 j).toEmbedding U
  let v' := v ∘ Equiv.swap 0 j
  let f' := fun x : Bits (n+1) => f (x ∘ Equiv.swap 0 j)
  have he' := placed_swap_coefficients U i j v f he
  have hm' : ∀ x, Complex.normSq (f' x)=1 := fun x => hfm _
  have hv' : WeightedTranslation (U'.eval*basisZ ((Equiv.swap 0 j) i)*U'.eval.conjTranspose) v' :=
    ⟨f',hm',he'⟩
  have hp := circuit_translation_even_any hcoh hf hn U' ((Equiv.swap 0 j) i) v' hv'
  have h0 : v' 0=true := by simpa [v'] using hj
  obtain ⟨r,hr,hfactor⟩ := changed_head_ratio hcoh hf hn U' ((Equiv.swap 0 j) i) v' f' hm' he' hp h0
  refine ⟨r,hr,fun x => ?_⟩
  have h := hfactor (Fin.tail (x ∘ Equiv.swap 0 j))
  simpa only [f',head_swap_update] using h

/-- Coordinate-local multiplicative ratios determine the complete coefficient
tensor. The constant is the genuine coefficient at the all-zero input. -/
theorem coefficient_product {n : ℕ} (f : Bits n → ℂ) (r : Fin n → ℂ)
    (hr : ∀ x i, f (Function.update x i true)=r i*f (Function.update x i false)) :
    ∀ x, f x=f (fun _ => false)*∏ i, if x i then r i else 1 := by
  induction n with
  | zero =>
    intro x
    have hx : x=(fun _ => false) := Subsingleton.elim _ _
    simp [hx]
  | succ n ih =>
    let g : Bits n → ℂ := fun x => f (Fin.cons false x)
    have hg : ∀ (x : Bits n) (i : Fin n), g (Function.update x i true)=r i.succ*g (Function.update x i false) := by
      intro x i
      have h := hr (Fin.cons false x) i.succ
      have he (b : Bool) : Function.update (Fin.cons false x : Bits (n+1)) i.succ b=
          (Fin.cons false (Function.update x i b) : Bits (n+1)) := by
        ext j
        refine Fin.cases ?_ (fun k => ?_) j
        · rw [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
          rfl
        · by_cases hk : k=i <;> simp [hk]
      simpa only [he] using h
    have htail := ih g (fun i => r i.succ) hg
    intro x
    have hhead := hr (Fin.cons false (Fin.tail x)) 0
    have hupdate (b : Bool) : Function.update (Fin.cons false (Fin.tail x)) 0 b=Fin.cons b (Fin.tail x) := by
      ext j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp [Fin.succ_ne_zero]
    rw [hupdate,hupdate] at hhead
    have he (b : Bool) : f (Fin.cons b (Fin.tail x))=(if b then r 0 else 1)*g (Fin.tail x) := by
      cases b
      · simp [g]
      · simpa only [ite_true] using hhead
    conv_lhs => rw [← Fin.cons_self_tail x,he]
    rw [htail,Fin.prod_univ_succ]
    have hg0 : g (fun _ => false)=f (fun _ => false) := by
      dsimp only [g]
      congr 1
      ext i
      refine Fin.cases rfl (fun _ => rfl) i
    rw [hg0]
    have htx : Fin.tail x=(fun i => x i.succ) := by rfl
    rw [htx]
    ring

end AmplitudeNorm.ComputationalReflection
