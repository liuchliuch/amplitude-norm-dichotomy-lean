import AmplitudeNorm.CoherentUnaryLieRecoveryGenericAssembly

/-! General homogeneous pencil coefficients, which may both be singular.
Recentering is used only to relabel an already-available output family, never
to assert that a GL₂ change preserves the available input ray set. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume
open scoped Topology Matrix.Norms.L2Operator

def IndependentPencil (A B : UnaryMatrix) : Prop :=
  ∀ a b : ℂ, a • A + b • B = 0 → a = 0 ∧ b = 0

def GeneralAvailablePencilCompiler (G : Library) (A B : UnaryMatrix)
    (F : Set (Fin 2 → ℂ)) : Prop :=
  ∀ t : Fin 2 → ℂ, t ≠ 0 → unaryVectorState t ∈ CoherentControl.rectangularClosure G 0 1 →
    (∀ w ∈ F, t 0 * w 1 ≠ w 0 * t 1) →
    ∃ u ∈ physicalUnaryGroup G, (u : UnaryMatrix) = t 0 • A + t 1 • B

theorem independent_pencil_projectively_injective (A B : UnaryMatrix)
    (hi : IndependentPencil A B) {s t : Fin 2 → ℂ} {c : ℂ}
    (he : s 0 • A + s 1 • B = c • (t 0 • A + t 1 • B)) :
    s 0 * t 1 = t 0 * s 1 := by
  have hh := hi (s 0 - c*t 0) (s 1 - c*t 1) (by
    linear_combination (norm := module) he)
  have h0 : s 0 = c*t 0 := sub_eq_zero.mp hh.1
  have h1 : s 1 = c*t 1 := sub_eq_zero.mp hh.2
  rw [h0,h1]; ring

theorem independent_pencil_nonproportional_recenter (A B : UnaryMatrix)
    (hi : IndependentPencil A B) (z : ℂ) : ¬ ∃ c : ℂ, B = c • (A + z • B) := by
  rintro ⟨c,hc⟩
  have hh := hi (-c) (1-c*z) (by linear_combination (norm := module) hc)
  have hc0 : c = 0 := neg_eq_zero.mp hh.1
  simp [hc0] at hh

/-- Select and relabel an already physically available affine family so its
constant output matrix is invertible. No available-input-set invariance is used. -/
theorem recenter_available_output_family (G : Library) (A B : UnaryMatrix)
    (hi : IndependentPencil A B) (T : Set ℂ) (hT : T.Infinite) (u : T → UnaryMatrixˣ)
    (huH : ∀ z, u z ∈ physicalUnaryGroup G)
    (hu : ∀ z : T, (u z : UnaryMatrix) = A + (z : ℂ) • B) :
    ∃ A' : UnaryMatrixˣ, (¬ ∃ c : ℂ, B = c • (A' : UnaryMatrix)) ∧
      ∃ T' : Set ℂ, T'.Infinite ∧ ∃ u' : T' → UnaryMatrixˣ,
        (∀ z, u' z ∈ physicalUnaryGroup G) ∧
        ∀ z : T', (u' z : UnaryMatrix) = (A' : UnaryMatrix) + (z : ℂ) • B := by
  obtain ⟨z₀,hz₀⟩ := hT.nonempty
  let z : T := ⟨z₀,hz₀⟩
  let T' := (fun t : ℂ => t-z₀) '' T
  have hT' : T'.Infinite := hT.image (fun a ha b hb hab => sub_left_inj.mp hab)
  have ht (t : T') : z₀ + (t : ℂ) ∈ T := by
    obtain ⟨r,hr,he⟩ := t.property
    rw [← he]
    simpa using hr
  let u' : T' → UnaryMatrixˣ := fun t => u ⟨z₀+t,ht t⟩
  refine ⟨u z,?_,T',hT',u',fun t => huH _,?_⟩
  · rw [hu]
    exact independent_pencil_nonproportional_recenter A B hi z₀
  · intro t
    dsimp [u']
    rw [hu,hu]
    dsimp [z]
    module

/-- Generic compilation on actual available rays produces an infinite output
family even when neither homogeneous coefficient is invertible. -/
theorem general_compiler_infinite_output_family {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (A B : UnaryMatrix) (hi : IndependentPencil A B)
    (F : Set (Fin 2 → ℂ)) (hF : F.Finite) (hFn : ∀ w ∈ F, w ≠ 0)
    (hcompile : GeneralAvailablePencilCompiler G A B F) :
    ∃ A' : UnaryMatrixˣ, (¬ ∃ c : ℂ, B = c • (A' : UnaryMatrix)) ∧
      ∃ T : Set ℂ, T.Infinite ∧ ∃ u : T → UnaryMatrixˣ,
        (∀ z, u z ∈ physicalUnaryGroup G) ∧
        ∀ z : T, (u z : UnaryMatrix) = (A' : UnaryMatrix) + (z : ℂ) • B := by
  let T := CoherentControlRecovery.affineClosureRays G \ ((fun w : Fin 2 → ℂ => w 1 / w 0) '' F)
  have hT : T.Infinite := (CoherentControlRecovery.filter_coherence_infinite_affine_closure_rays
    hfilter hcoh).sdiff (hF.image _)
  have hav (z : T) : unaryVectorState ![1,(z : ℂ)] ∈ CoherentControl.rectangularClosure G 0 1 := by
    have he : unaryVectorState ![1,(z : ℂ)] = CoherentControlRecovery.affineUnaryState z := by
      ext y x
      change ![1,(z : ℂ)] (finTwoEquiv.symm (y 0)) = if y 0 then (z : ℂ) else 1
      cases y 0 <;> rfl
    rw [he]; exact z.property.1
  have havoid (z : T) : ∀ w ∈ F, (![1,(z : ℂ)] : Fin 2 → ℂ) 0 * w 1 ≠
      w 0 * (![1,(z : ℂ)] : Fin 2 → ℂ) 1 := by
    intro w hw he
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,one_mul] at he
    by_cases hw0 : w 0 = 0
    · have hw1 : w 1 = 0 := by simpa [hw0] using he
      apply hFn w hw; ext i; fin_cases i <;> simp [hw0,hw1]
    · apply z.property.2
      exact ⟨w,hw,(div_eq_iff hw0).mpr (by simpa [mul_comm] using he)⟩
  have hex (z : T) := hcompile ![1,(z : ℂ)] (by intro h; have := congrFun h 0; simp at this)
    (hav z) (havoid z)
  choose u hu he using hex
  exact recenter_available_output_family G A B hi T hT u hu (fun z => by simpa using he z)

/-- General homogeneous accumulation. Only the limit pencil value must be a
unit; the coefficient matrices may be singular. -/
theorem general_homogeneous_accumulation (G : Library) (A B : UnaryMatrix)
    (hi : IndependentPencil A B) (r : Fin 2 → ℂ) (v : UnaryMatrixˣ)
    (hv : (v : UnaryMatrix) = r 0 • A + r 1 • B)
    (s : ℕ → Fin 2 → ℂ) (hs : Filter.Tendsto s Filter.atTop (𝓝 r))
    (hsep : ∀ n, s n 0 * r 1 ≠ r 0 * s n 1)
    (havailable : ∀ n, ∃ u ∈ physicalUnaryGroup G, (u : UnaryMatrix) = s n 0 • A + s n 1 • B) :
    ∃ X ∈ physicalUnaryLie G, X ≠ 0 := by
  choose u hu he using havailable
  have hs0 := ((continuous_apply 0).tendsto r).comp hs
  have hs1 := ((continuous_apply 1).tendsto r).comp hs
  have hlim : Filter.Tendsto (fun n => (u n : UnaryMatrix)) Filter.atTop (𝓝 (v : UnaryMatrix)) := by
    simpa only [he,hv,Function.comp_def] using (hs0.smul_const A).add (hs1.smul_const B)
  have hvH : v ∈ physicalUnaryGroup G := by
    apply (ClosedSubgroupLie.unit_mem_closure_image_iff _ (isClosed_physicalUnaryGroup G) v).mp
    apply isClosed_closure.mem_of_tendsto hlim
    exact Filter.Eventually.of_forall (fun n => subset_closure ⟨u n,hu n,rfl⟩)
  let u' : ℕ → UnaryMatrixˣ := fun n => u n * v⁻¹
  apply physicalUnaryLie_nonzero_of_nonscalar_sequence G u'
  · intro n; exact (physicalUnaryGroup G).mul_mem (hu n) ((physicalUnaryGroup G).inv_mem hvH)
  · simpa only [u',Units.val_mul,Units.mul_inv] using hlim.mul_const (↑(v⁻¹) : UnaryMatrix)
  · rintro n ⟨c,hc⟩
    have hh := congrArg (fun M : UnaryMatrix => M * (v : UnaryMatrix)) hc
    change ((u n : UnaryMatrix) * (↑(v⁻¹) : UnaryMatrix)) * (v : UnaryMatrix) = _ at hh
    simp only [mul_assoc,Units.inv_mul,mul_one,Matrix.smul_mul,one_mul] at hh
    rw [he n,hv] at hh
    exact hsep n (independent_pencil_projectively_injective A B hi hh)

/-- The original physical assumptions plus a genuine general-coefficient
compiler and no-frame obstruction give a nonzero tracefree physical Lie algebra.
This is the form matching the actual circuit compiler's possibly singular A₀,A₁. -/
theorem physicalUnaryLie_nonzero_of_general_compiler {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (A B : UnaryMatrix) (hi : IndependentPencil A B)
    (F : Set (Fin 2 → ℂ)) (hF : F.Finite) (hFn : ∀ w ∈ F, w ≠ 0)
    (hcompile : GeneralAvailablePencilCompiler G A B F) (hno : NoUnitaryMonomialFrame G) :
    ∃ X ∈ physicalUnaryLie G, X ≠ 0 := by
  obtain ⟨A',hnon,T,hT,u,huH,hu⟩ := general_compiler_infinite_output_family
    hfilter hcoh A B hi F hF hFn hcompile
  have horbit := all_orbits_infinite_of_pencil_no_frame G A' B hnon T hT u hu huH hno
  obtain ⟨s,hnorm,hdist,havailable⟩ := filter_coherence_normalized_available_sequence hfilter hcoh
  obtain ⟨r,hr,φ,hφ,hlim,hsep⟩ := projective_sphere_subsequence s hnorm hdist
  have hravailable : unaryVectorState r ∈ CoherentControl.rectangularClosure G 0 1 := by
    have hc : Continuous unaryVectorState := by unfold unaryVectorState; fun_prop
    apply isClosed_closure.mem_of_tendsto (hc.continuousAt.tendsto.comp hlim)
    exact Filter.Eventually.of_forall (fun n => havailable (φ n))
  obtain ⟨U,hU,havoid⟩ := infinite_orbit_avoids_finite_directions
    (physicalUnaryGroup G) r hr (horbit r hr) F hF hFn
  obtain ⟨v,hvH,hv⟩ := hcompile _ (unit_mulVec_ne_zero U hr)
    (available_vector_mulVec G U hU hravailable) havoid
  have hm := moved_projective_sequence U (s ∘ φ) hlim hsep
  have hgood := eventually_avoid_finite_directions F hF
    (fun n => (U : UnaryMatrix) *ᵥ s (φ n)) hm.1 havoid
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hgood
  apply general_homogeneous_accumulation G A B hi ((U : UnaryMatrix) *ᵥ r) v hv
    (fun n => (U : UnaryMatrix) *ᵥ s (φ (n+N)))
    (hm.1.comp (Filter.tendsto_add_atTop_nat N)) (fun n => hm.2 (n+N))
  intro n
  have hsne : s (φ (n+N)) ≠ 0 := by intro hz; have hh := hnorm (φ (n+N)); simp [hz] at hh
  exact hcompile _ (unit_mulVec_ne_zero U hsne)
    (available_vector_mulVec G U hU (havailable (φ (n+N)))) (hN _ (by omega))

end AmplitudeNorm.CoherentUnaryLieRecovery
