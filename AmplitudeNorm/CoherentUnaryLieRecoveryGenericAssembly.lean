import AmplitudeNorm.CoherentUnaryLieRecoveryOrthogonalFrame
import AmplitudeNorm.CoherentControlRecoveryPhysicalGrid

/-! Physical assembly of projective nondiscreteness from original coherence and
filter assumptions. Only the genuine generic reversible homogeneous compiler
and native no-monomial-frame result remain as algebraic inputs. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume
open scoped Topology

/-- This predicate is precisely a property of the actual reversible group;
the unitary quantifier describes mathematical coordinates only. -/
def NoUnitaryMonomialFrame (G : Library) : Prop :=
  ∀ V : Matrix Bool Bool ℂ, V.conjTranspose * V = 1 → V * V.conjTranspose = 1 →
    ¬ (∀ U ∈ physicalUnaryGroup G,
      ((V.conjTranspose.submatrix finTwoEquiv finTwoEquiv * (U : UnaryMatrix) *
          V.submatrix finTwoEquiv finTwoEquiv) 0 1 = 0 ∧
        (V.conjTranspose.submatrix finTwoEquiv finTwoEquiv * (U : UnaryMatrix) *
          V.submatrix finTwoEquiv finTwoEquiv) 1 0 = 0) ∨
      ((V.conjTranspose.submatrix finTwoEquiv finTwoEquiv * (U : UnaryMatrix) *
          V.submatrix finTwoEquiv finTwoEquiv) 0 0 = 0 ∧
        (V.conjTranspose.submatrix finTwoEquiv finTwoEquiv * (U : UnaryMatrix) *
          V.submatrix finTwoEquiv finTwoEquiv) 1 1 = 0))

theorem all_orbits_infinite_of_pencil_no_frame (G : Library)
    (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hnonconstant : ¬ ∃ c : ℂ, B = c • (A : UnaryMatrix))
    (T : Set ℂ) (hT : T.Infinite) (u : T → UnaryMatrixˣ)
    (hu : ∀ z : T, (u z : UnaryMatrix) = (A : UnaryMatrix) + (z : ℂ) • B)
    (huH : ∀ z : T, u z ∈ physicalUnaryGroup G) (hno : NoUnitaryMonomialFrame G) :
    ∀ v : Fin 2 → ℂ, v ≠ 0 → (groupRayOrbit (physicalUnaryGroup G) v).Infinite := by
  intro v hv hf
  obtain ⟨w,hw,hd,horth,hpair⟩ := physical_finite_orbit_orthogonal_pair_of_pencil
    G A B hnonconstant T hT u hu huH v hv hf
  obtain ⟨V,hVl,hVr,hmono⟩ := orthogonal_pair_bool_unitary_frame v w hv hw horth
  exact hno V hVl hVr (fun U hU => hmono U (hpair U hU))

/-- A generic homogeneous compiler acts only on actual available preparations,
not on all complex rays. Its finite exceptional set consists of nonzero
homogeneous representatives. -/
def AvailablePencilCompiler (G : Library) (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (F : Set (Fin 2 → ℂ)) : Prop :=
  ∀ t : Fin 2 → ℂ, t ≠ 0 → unaryVectorState t ∈ CoherentControl.rectangularClosure G 0 1 →
    (∀ w ∈ F, t 0 * w 1 ≠ w 0 * t 1) →
    ∃ u ∈ physicalUnaryGroup G, (u : UnaryMatrix) = t 0 • (A : UnaryMatrix) + t 1 • B

/-- The original infinite available-ray theorem, after deleting the finitely
many exceptional affine charts, supplies an infinite actual reversible pencil.
No inverse of the original filter gadget is assumed. -/
theorem infinite_reversible_pencil_of_available_compiler {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (A : UnaryMatrixˣ) (B : UnaryMatrix) (F : Set (Fin 2 → ℂ))
    (hF : F.Finite) (hFn : ∀ w ∈ F, w ≠ 0) (hcompile : AvailablePencilCompiler G A B F) :
    ∃ T : Set ℂ, T.Infinite ∧ ∃ u : T → UnaryMatrixˣ,
      (∀ z, u z ∈ physicalUnaryGroup G) ∧
      ∀ z : T, (u z : UnaryMatrix) = (A : UnaryMatrix) + (z : ℂ) • B := by
  let T := CoherentControlRecovery.affineClosureRays G \ ((fun w : Fin 2 → ℂ => w 1 / w 0) '' F)
  have hT : T.Infinite := (CoherentControlRecovery.filter_coherence_infinite_affine_closure_rays
    hfilter hcoh).diff (hF.image _)
  have hav (z : T) : unaryVectorState ![1,(z : ℂ)] ∈ CoherentControl.rectangularClosure G 0 1 := by
    have he : unaryVectorState ![1,(z : ℂ)] = CoherentControlRecovery.affineUnaryState z := by
      ext y x
      change ![1,(z : ℂ)] (finTwoEquiv.symm (y 0)) = if y 0 then (z : ℂ) else 1
      cases y 0 <;> rfl
    rw [he]
    exact z.property.1
  have havoid (z : T) : ∀ w ∈ F, (![1,(z : ℂ)] : Fin 2 → ℂ) 0 * w 1 ≠
      w 0 * (![1,(z : ℂ)] : Fin 2 → ℂ) 1 := by
    intro w hw he
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,one_mul] at he
    by_cases hw0 : w 0 = 0
    · have hw1 : w 1 = 0 := by simpa [hw0] using he
      apply hFn w hw
      ext i; fin_cases i <;> simp [hw0,hw1]
    · apply z.property.2
      refine ⟨w,hw,?_⟩
      apply (div_eq_iff hw0).mpr
      simpa [mul_comm] using he
  have hex (z : T) := hcompile ![1,(z : ℂ)] (by intro h; have := congrFun h 0; simp at this)
    (hav z) (havoid z)
  choose u hu he using hex
  refine ⟨T,hT,u,hu,?_⟩
  intro z
  simpa using he z

/-- Projectively nonzero physical Lie algebra, with the analytic/topological
work fully discharged. Remaining inputs are exactly the generic physical
compiler and native no-monomial-frame obstruction. -/
theorem physicalUnaryLie_nonzero_of_available_compiler {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hnonconstant : ¬ ∃ c : ℂ, B = c • (A : UnaryMatrix))
    (F : Set (Fin 2 → ℂ)) (hF : F.Finite) (hFn : ∀ w ∈ F, w ≠ 0)
    (hcompile : AvailablePencilCompiler G A B F) (hno : NoUnitaryMonomialFrame G) :
    ∃ X ∈ physicalUnaryLie G, X ≠ 0 := by
  obtain ⟨T,hT,u,huH,hu⟩ := infinite_reversible_pencil_of_available_compiler
    hfilter hcoh A B F hF hFn hcompile
  have horbit := all_orbits_infinite_of_pencil_no_frame G A B hnonconstant T hT u hu huH hno
  obtain ⟨s,hnorm,hdist,havailable⟩ := filter_coherence_normalized_available_sequence hfilter hcoh
  obtain ⟨r,hr,φ,hφ,hlim,hsep⟩ := projective_sphere_subsequence s hnorm hdist
  have hravailable : unaryVectorState r ∈ CoherentControl.rectangularClosure G 0 1 := by
    have hc : Continuous unaryVectorState := by unfold unaryVectorState; fun_prop
    apply isClosed_closure.mem_of_tendsto (hc.continuousAt.tendsto.comp hlim)
    exact Filter.Eventually.of_forall (fun n => havailable (φ n))
  obtain ⟨U,hU,havoid⟩ := infinite_orbit_avoids_finite_directions
    (physicalUnaryGroup G) r hr (horbit r hr) F hF hFn
  have hUr := unit_mulVec_ne_zero U hr
  obtain ⟨v,hvH,hv⟩ := hcompile _ hUr (available_vector_mulVec G U hU hravailable) havoid
  have hm := moved_projective_sequence U (s ∘ φ) hlim hsep
  apply physicalUnaryLie_nonzero_of_generic_homogeneous_accumulation G A B hnonconstant
    ((U : UnaryMatrix) *ᵥ r) v hv (fun n => (U : UnaryMatrix) *ᵥ s (φ n))
    hm.1 hm.2 F hF havoid
  intro n hn
  have hsne : s (φ n) ≠ 0 := by intro hz; have hh := hnorm (φ n); simp [hz] at hh
  exact hcompile _ (unit_mulVec_ne_zero U hsne)
    (available_vector_mulVec G U hU (havailable (φ n))) hn

end AmplitudeNorm.CoherentUnaryLieRecovery
