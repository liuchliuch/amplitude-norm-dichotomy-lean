import AmplitudeNorm.PhysicalRatioGroup
import AmplitudeNorm.PhysicalRatioRigidity
import Mathlib.Topology.Instances.Matrix

namespace AmplitudeNorm.PositiveFilterClosure
open FilteredCircuitProbabilities DiscreteRatioRigidity OddResourceInverse

/-- Projective normalization is external: the scalar is nonzero but is not an
additional physical gate. Every underlying matrix is an actual forward gadget. -/
def scalarSaturated (G : Library) : Set (QMatrix 1) :=
  {M | ∃ T : Gadget G 1 1, ∃ z : ℂ, z ≠ 0 ∧ z • T.matrix = M}

noncomputable def positiveDiagonal (a b : ℝ) : QMatrix 1 :=
  Matrix.diagonal (fun x : Bits 1 => ((if x 0 then b else a : ℝ) : ℂ))

/-- One witnessed ratio gives its normalized positive diagonal only after an
explicit nonzero scalar normalization, not as an unscaled physical gadget. -/
theorem ratio_normalization {G : Library} {u : ℝˣ}
    (hu : PositiveUnaryRatio G u) {β : ℝ} (hβ : 0 < β) :
    positiveDiagonal (β * (u : ℝ)) β ∈ scalarSaturated G := by
  obtain ⟨T,z,a,b,hz,ha,hb,hT,hu⟩ := hu
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hb
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hβ
  refine ⟨T, (β : ℂ) / (z*(b : ℂ)), div_ne_zero hβC (mul_ne_zero hz hbC), ?_⟩
  rw [hT, smul_smul, ← Matrix.diagonal_smul]
  unfold positiveDiagonal
  congr 1
  funext x
  cases hx : x 0 <;> simp [hx, smul_eq_mul, hu] <;> field_simp

/-- Every positive diagonal is in the projective closure of actual Γ gadgets,
conditional only on the explicitly supplied odd cup and cap. -/
theorem positive_diagonal_dagger_closure {G : Library}
    (hG : ¬ G.HasForwardCoherence) (hfilter : G.HasUnaryFilter)
    (cup : Gadget (DaggerLibrary.library G) 0 2)
    (cap : Gadget (DaggerLibrary.library G) 2 0) (a b c d : ℂ)
    (hcup : ∀ y x, cup.matrix y x = odd a b y)
    (hcap : ∀ y x, cap.matrix y x = odd c d x)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    positiveDiagonal α β ∈ closure (scalarSaturated (DaggerLibrary.library G)) := by
  let f : ℝ → QMatrix 1 := fun t => positiveDiagonal (β * Real.exp t) β
  have hf : Continuous f := by
    apply continuous_pi
    intro y
    apply continuous_pi
    intro x
    dsimp only [f, positiveDiagonal]
    simp only [Matrix.diagonal_apply]
    split_ifs <;> fun_prop
  have hlog : Real.log (α/β) ∈ closure
      (logSubgroup (positiveRatioGroup (DaggerLibrary.library G)) : Set ℝ) := by
    change Real.log (α/β) ∈ (logSubgroup (positiveRatioGroup (DaggerLibrary.library G))).topologicalClosure
    rw [PhysicalRatioRigidity.log_ratio_closure_eq_top hG hfilter]
    trivial
  have himage := image_closure_subset_closure_image hf (Set.mem_image_of_mem f hlog)
  have hsub : f '' (logSubgroup (positiveRatioGroup (DaggerLibrary.library G)) : Set ℝ) ⊆
      scalarSaturated (DaggerLibrary.library G) := by
    rintro M ⟨t, ⟨u, hu, rfl⟩, rfl⟩
    have hactual := (PhysicalRatioGroup.mem_positiveRatioGroup_iff cup cap a b c d
      hcup hcap ha hb hc hd u).mp hu
    have hpos : 0 < (u : ℝ) := by
      obtain ⟨_,_,r,s,_,hr,hs,_,he⟩ := hactual
      rw [he]
      exact div_pos hr hs
    simpa only [f, Real.exp_log hpos] using ratio_normalization hactual hβ
  have h := closure_mono hsub himage
  have he : f (Real.log (α/β)) = positiveDiagonal α β := by
    dsimp only [f]
    rw [Real.exp_log (div_pos hα hβ)]
    congr 1
    field_simp
  rwa [he] at h

/-- Adjoint completion transfers to forward scalar-saturated closure by continuity
of the fixed nonzero scalar; no normalization scalar is absorbed into a gate. -/
theorem dagger_saturation_subset_forward_closure (G : Library) :
    scalarSaturated (DaggerLibrary.library G) ⊆ closure (scalarSaturated G) := by
  rintro M ⟨T,z,hz,rfl⟩
  have hcont : Continuous (fun A : QMatrix 1 => z • A) := by fun_prop
  have h := image_closure_subset_closure_image hcont
    (Set.mem_image_of_mem _ (DaggerLibrary.gadget_mem_forward_closure T))
  apply closure_mono ?_ h
  rintro B ⟨A, ⟨C,rfl⟩,rfl⟩
  exact ⟨(DaggerLibrary.signedGadget T).realize C,z,hz,rfl⟩

/-- Full positive-diagonal projective closure over the original forward library.
The only odd-resource premise is the explicit actual Γ cup/cap, with all four
coefficients nonzero. This does not assert unscaled physical realizability. -/
theorem positive_diagonal_forward_closure {G : Library}
    (hG : ¬ G.HasForwardCoherence) (hfilter : G.HasUnaryFilter)
    (cup : Gadget (DaggerLibrary.library G) 0 2)
    (cap : Gadget (DaggerLibrary.library G) 2 0) (a b c d : ℂ)
    (hcup : ∀ y x, cup.matrix y x = odd a b y)
    (hcap : ∀ y x, cap.matrix y x = odd c d x)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    positiveDiagonal α β ∈ closure (scalarSaturated G) :=
  (closure_minimal (dagger_saturation_subset_forward_closure G) isClosed_closure)
    (positive_diagonal_dagger_closure hG hfilter cup cap a b c d hcup hcap ha hb hc hd hα hβ)

end AmplitudeNorm.PositiveFilterClosure
