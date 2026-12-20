import AmplitudeNorm.ComputationalReflectionOverlapCoordinates

/-! One genuine changed reference axis aligns every coordinate of every
genuine reflection. All factorization conclusions are derived from overlaps. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflection
open CircuitTensor CircuitUnitarity CliffordPlacement
open scoped BigOperators

 theorem coordinate_ratio_in_reference_pair {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {m n : ℕ}
    (U : Circuit (DaggerLibrary.library G) (m+1)) (i j : Fin (m+1))
    (v : Bits (m+1)) (f : Bits (m+1) → ℂ) (hfm : ∀ x, Complex.normSq (f x)=1)
    (he : ∀ y x, (U.eval*basisZ i*U.eval.conjTranspose) y x=if y=translate v x then f x else 0)
    (V : Circuit (DaggerLibrary.library G) (n+1)) (k : Fin (n+1))
    (w : Bits (n+1)) (g : Bits (n+1) → ℂ) (hgm : ∀ x, Complex.normSq (g x)=1)
    (hg : ∀ y x, (V.eval*basisZ k*V.eval.conjTranspose) y x=if y=translate w x then g x else 0)
    (hw : w 0=true) (q : ℂ) (hq : ∀ x, g (Fin.cons true x)=q*g (Fin.cons false x)) :
    ∃ r : ℂ, (if v j then r=q ∨ r= -q else r=1 ∨ r= -1) ∧
      ∀ x, f (Function.update x j true)=r*f (Function.update x j false) := by
  let U' := embed (Equiv.swap 0 j).toEmbedding U
  let v' := v ∘ Equiv.swap 0 j
  let f' := fun x : Bits (m+1) => f (x ∘ Equiv.swap 0 j)
  have he' := placed_swap_coefficients U i j v f he
  have hm' : ∀ x, Complex.normSq (f' x)=1 := fun x => hfm _
  have hv' : WeightedTranslation (U'.eval*basisZ ((Equiv.swap 0 j) i)*U'.eval.conjTranspose) v' :=
    ⟨f',hm',he'⟩
  have hp := circuit_translation_even_any hcoh hf hn U' ((Equiv.swap 0 j) i) v' hv'
  cases hj : v j
  · have h0 : v' 0=false := by simpa [v'] using hj
    obtain ⟨r,hr,hfactor⟩ := unchanged_head_ratio hcoh hf hn U' V ((Equiv.swap 0 j) i) k
      v' w f' g hm' hgm he' hg h0 hw
    refine ⟨r,by simpa [hj] using hr,fun x => ?_⟩
    simpa only [f',head_swap_update] using hfactor (Fin.tail (x ∘ Equiv.swap 0 j))
  · have h0 : v' 0=true := by simpa [v'] using hj
    obtain ⟨r,hr,hfactor⟩ := changed_head_ratio hcoh hf hn U' ((Equiv.swap 0 j) i)
      v' f' hm' he' hp h0
    have ha := changed_head_ratios_align hcoh hf hn U' V ((Equiv.swap 0 j) i) k
      v' w f' g hm' hgm he' hg hp h0 hw r q hfactor hq
    refine ⟨r,by simpa [hj] using ha,fun x => ?_⟩
    simpa only [f',head_swap_update] using hfactor (Fin.tail (x ∘ Equiv.swap 0 j))

/-- Full coefficient factorization and a single common pair of changed axes. -/
theorem coefficients_in_reference_pair {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {m n : ℕ}
    (U : Circuit (DaggerLibrary.library G) (m+1)) (i : Fin (m+1))
    (v : Bits (m+1)) (f : Bits (m+1) → ℂ) (hfm : ∀ x, Complex.normSq (f x)=1)
    (he : ∀ y x, (U.eval*basisZ i*U.eval.conjTranspose) y x=if y=translate v x then f x else 0)
    (V : Circuit (DaggerLibrary.library G) (n+1)) (k : Fin (n+1))
    (w : Bits (n+1)) (g : Bits (n+1) → ℂ) (hgm : ∀ x, Complex.normSq (g x)=1)
    (hg : ∀ y x, (V.eval*basisZ k*V.eval.conjTranspose) y x=if y=translate w x then g x else 0)
    (hw : w 0=true) (q : ℂ) (hq : ∀ x, g (Fin.cons true x)=q*g (Fin.cons false x)) :
    ∃ r : Fin (m+1) → ℂ,
      (∀ j, if v j then r j=q ∨ r j= -q else r j=1 ∨ r j= -1) ∧
      ∀ x, f x=f (fun _ => false)*∏ j,if x j then r j else 1 := by
  choose r hr hfactor using fun j => coordinate_ratio_in_reference_pair hcoh hf hn U i j v f hfm he
    V k w g hgm hg hw q hq
  exact ⟨r,hr,coefficient_product f r (fun x j => hfactor j x)⟩

end AmplitudeNorm.ComputationalReflection
