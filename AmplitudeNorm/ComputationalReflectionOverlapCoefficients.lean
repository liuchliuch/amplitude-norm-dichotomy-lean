import AmplitudeNorm.ComputationalReflectionOverlapSigns

/-! Self-overlap forces a one-site tensor factor. Cross-overlap aligns changed
axes, and fixes unchanged axes to the computational I/Z pair. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflection
open CircuitTensor CircuitUnitarity CliffordPlacement

 theorem actual_overlap_dichotomy {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {m n : ℕ}
    (U : Circuit (DaggerLibrary.library G) (m+1)) (V : Circuit (DaggerLibrary.library G) (n+1))
    (i : Fin (m+1)) (j : Fin (n+1)) {v : Bits (m+1)} {w : Bits (n+1)}
    (hv : WeightedTranslation (U.eval*basisZ i*U.eval.conjTranspose) v)
    (hw : WeightedTranslation (V.eval*basisZ j*V.eval.conjTranspose) w)
    (hne : extendBits (overlapLeft m n) v ≠ extendBits (overlapRight m n) w) :
    let R := liftMatrix (overlapLeft m n) (U.eval*basisZ i*U.eval.conjTranspose)
    let S := liftMatrix (overlapRight m n) (V.eval*basisZ j*V.eval.conjTranspose)
    R*S=S*R ∨ R*S=-(S*R) := by
  have h := circuit_dichotomy_any hcoh hf hn
    (embed (overlapLeft m n) U) (embed (overlapRight m n) V)
    (overlapLeft m n i) (overlapRight m n j)
    (placed_reflection_translation _ U i hv) (placed_reflection_translation _ V j hw) hne
  simpa only [embed_reflection] using h

/-- Two identical changed axes cannot anticommute when their copies meet at
one site: one nonzero product coefficient is equal to its own negative. -/
theorem changed_head_self_overlap_commutes {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (U : Circuit (DaggerLibrary.library G) (n+1)) (i : Fin (n+1))
    (v : Bits (n+1)) (f : Bits (n+1) → ℂ)
    (hfn : ∀ x, f x ≠ 0) (hfmod : ∀ x, Complex.normSq (f x)=1)
    (he : ∀ y x, (U.eval*basisZ i*U.eval.conjTranspose) y x=
      if y=translate v x then f x else 0)
    (hp : parity v=false) (h0 : v 0=true) :
    let R := U.eval*basisZ i*U.eval.conjTranspose
    liftMatrix (overlapLeft n n) R*liftMatrix (overlapRight n n) R=
      liftMatrix (overlapRight n n) R*liftMatrix (overlapLeft n n) R := by
  let R := U.eval*basisZ i*U.eval.conjTranspose
  rcases actual_overlap_dichotomy hcoh hf hn U U i i ⟨f,hfmod,he⟩ ⟨f,hfmod,he⟩
    (overlap_extensions_ne v v hp h0) with hc | ha
  · exact hc
  · have ha' : liftMatrix (overlapLeft n n) R*liftMatrix (overlapRight n n) R=
        (-1 : ℂ) • (liftMatrix (overlapRight n n) R*liftMatrix (overlapLeft n n) R) := by
      simpa only [neg_one_smul] using ha
    have h := overlap_coefficient_relation R R v v f f he he (-1) ha' false
      (fun _ => false) (fun _ => false)
    simp only [h0,Bool.true_xor,Bool.not_false] at h
    have hz : f (Fin.cons true (fun _ => false))*f (Fin.cons false (fun _ => false))=0 := by
      linear_combination (1/2 : ℂ)*h
    exact (mul_ne_zero (hfn _) (hfn _) hz).elim

/-- The coefficient ratio across a changed leading bit is independent of all
other inputs. This is the actual one-site Schmidt-rank-one conclusion. -/
theorem changed_head_ratio {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {n : ℕ}
    (U : Circuit (DaggerLibrary.library G) (n+1)) (i : Fin (n+1))
    (v : Bits (n+1)) (f : Bits (n+1) → ℂ)
    (hfmod : ∀ x, Complex.normSq (f x)=1)
    (he : ∀ y x, (U.eval*basisZ i*U.eval.conjTranspose) y x=
      if y=translate v x then f x else 0)
    (hp : parity v=false) (h0 : v 0=true) :
    ∃ r : ℂ, Complex.normSq r=1 ∧ ∀ x : Bits n, f (Fin.cons true x)=r*f (Fin.cons false x) := by
  have hfn (x : Bits (n+1)) : f x ≠ 0 := by
    intro h
    have hh := hfmod x
    simp [h] at hh
  have hc := changed_head_self_overlap_commutes hcoh hf hn U i v f hfn hfmod he hp h0
  let z : Bits n := fun _ => false
  refine ⟨f (Fin.cons true z)/f (Fin.cons false z),?_,?_⟩
  · simp [Complex.normSq_div,hfmod]
  · intro x
    have h := overlap_coefficient_relation _ _ v v f f he he 1 (by simpa using hc) false x z
    simp only [h0,Bool.true_xor,Bool.not_false,one_mul] at h
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff (hfn _)).mpr h


 theorem actual_overlap_coefficients {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {m n : ℕ}
    (U : Circuit (DaggerLibrary.library G) (m+1)) (V : Circuit (DaggerLibrary.library G) (n+1))
    (i : Fin (m+1)) (j : Fin (n+1)) (v : Bits (m+1)) (w : Bits (n+1))
    (f : Bits (m+1) → ℂ) (g : Bits (n+1) → ℂ)
    (hfm : ∀ x, Complex.normSq (f x)=1) (hgm : ∀ x, Complex.normSq (g x)=1)
    (hR : ∀ y x, (U.eval*basisZ i*U.eval.conjTranspose) y x=if y=translate v x then f x else 0)
    (hS : ∀ y x, (V.eval*basisZ j*V.eval.conjTranspose) y x=if y=translate w x then g x else 0)
    (hne : extendBits (overlapLeft m n) v ≠ extendBits (overlapRight m n) w) :
    ∃ a : ℂ, (a=1 ∨ a= -1) ∧ ∀ b x y,
      f (Fin.cons (Bool.xor (w 0) b) x)*g (Fin.cons b y)=
        a*(g (Fin.cons (Bool.xor (v 0) b) y)*f (Fin.cons b x)) := by
  rcases actual_overlap_dichotomy hcoh hf hn U V i j ⟨f,hfm,hR⟩ ⟨g,hgm,hS⟩ hne with hc | ha
  · exact ⟨1,Or.inl rfl,overlap_coefficient_relation _ _ v w f g hR hS 1 (by simpa using hc)⟩
  · exact ⟨-1,Or.inr rfl,overlap_coefficient_relation _ _ v w f g hR hS (-1)
      (by simpa only [neg_one_smul] using ha)⟩

/-- Changed local axes in any two genuine reflections differ only by a sign
in their head coefficient ratios, even when the original widths differ. -/
theorem changed_head_ratios_align {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {m n : ℕ}
    (U : Circuit (DaggerLibrary.library G) (m+1)) (V : Circuit (DaggerLibrary.library G) (n+1))
    (i : Fin (m+1)) (j : Fin (n+1)) (v : Bits (m+1)) (w : Bits (n+1))
    (f : Bits (m+1) → ℂ) (g : Bits (n+1) → ℂ)
    (hfm : ∀ x, Complex.normSq (f x)=1) (hgm : ∀ x, Complex.normSq (g x)=1)
    (hR : ∀ y x, (U.eval*basisZ i*U.eval.conjTranspose) y x=if y=translate v x then f x else 0)
    (hS : ∀ y x, (V.eval*basisZ j*V.eval.conjTranspose) y x=if y=translate w x then g x else 0)
    (hp : parity v=false) (h0 : v 0=true) (hw0 : w 0=true)
    (r s : ℂ) (hr : ∀ x, f (Fin.cons true x)=r*f (Fin.cons false x))
    (hs : ∀ x, g (Fin.cons true x)=s*g (Fin.cons false x)) : r=s ∨ r= -s := by
  obtain ⟨a,ha,he⟩ := actual_overlap_coefficients hcoh hf hn U V i j v w f g hfm hgm hR hS
    (overlap_extensions_ne v w hp h0)
  let x : Bits m := fun _ => false
  let y : Bits n := fun _ => false
  have hnz : f (Fin.cons false x)*g (Fin.cons false y) ≠ 0 := by
    apply mul_ne_zero
    · intro h; have hh := hfm (Fin.cons false x); simp [h] at hh
    · intro h; have hh := hgm (Fin.cons false y); simp [h] at hh
  have hh := he false x y
  simp only [h0,hw0,Bool.true_xor,Bool.not_false,hr,hs] at hh
  have heq : r=a*s := mul_right_cancel₀ hnz (by linear_combination hh)
  rcases ha with ha | ha
  · left; simpa [ha] using heq
  · right; simpa [ha] using heq

/-- An unchanged local coordinate has only the I/Z possibilities. -/
theorem unchanged_head_ratio {G : Library} (hcoh : ¬G.HasForwardCoherence)
    (hf : ¬G.HasUnaryFilter) (hn : ¬∀ g, IsMonomial (G.matrix g)) {m n : ℕ}
    (U : Circuit (DaggerLibrary.library G) (m+1)) (V : Circuit (DaggerLibrary.library G) (n+1))
    (i : Fin (m+1)) (j : Fin (n+1)) (v : Bits (m+1)) (w : Bits (n+1))
    (f : Bits (m+1) → ℂ) (g : Bits (n+1) → ℂ)
    (hfm : ∀ x, Complex.normSq (f x)=1) (hgm : ∀ x, Complex.normSq (g x)=1)
    (hR : ∀ y x, (U.eval*basisZ i*U.eval.conjTranspose) y x=if y=translate v x then f x else 0)
    (hS : ∀ y x, (V.eval*basisZ j*V.eval.conjTranspose) y x=if y=translate w x then g x else 0)
    (h0 : v 0=false) (hw0 : w 0=true) :
    ∃ a : ℂ, (a=1 ∨ a= -1) ∧ ∀ x, f (Fin.cons true x)=a*f (Fin.cons false x) := by
  have hne : extendBits (overlapLeft m n) v ≠ extendBits (overlapRight m n) w := by
    intro he
    have h := congrFun he 0
    have hl : extendBits (overlapLeft m n) v 0=v 0 := extend_on _ _ 0
    have hr : extendBits (overlapRight m n) w 0=w 0 := extend_on _ _ 0
    rw [hl,hr,h0,hw0] at h
    exact Bool.noConfusion h
  obtain ⟨a,ha,he⟩ := actual_overlap_coefficients hcoh hf hn U V i j v w f g hfm hgm hR hS hne
  refine ⟨a,ha,?_⟩
  intro x
  let y : Bits n := fun _ => false
  have hnz : g (Fin.cons false y) ≠ 0 := by
    intro h; have hh := hgm (Fin.cons false y); simp [h] at hh
  have h := he false x y
  simp only [h0,hw0,Bool.true_xor,Bool.false_xor,Bool.not_false] at h
  apply mul_right_cancel₀ hnz
  linear_combination h

end AmplitudeNorm.ComputationalReflection
