import AmplitudeNorm.CoherentUnaryLieRecoverySingleOrbit

/-! The finite-orbit branch of the actual reversible unary group, using an
infinite nonconstant reversible pencil and adjoint stability, not a reversible
positive filter. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume

theorem collinear_of_vectorChart_eq {v w : Fin 2 → ℂ} (h : vectorChart v = vectorChart w) :
    v 0 * w 1 = w 0 * v 1 := by
  by_contra hn
  exact ProjectiveGrid.chart_ne_of_distinct (v 0,v 1) (w 0,w 1) hn h

theorem preserves_pair_of_image_charts (U : UnaryMatrixˣ) (v w : Fin 2 → ℂ)
    (hv : v ≠ 0) (hw : w ≠ 0) (hd : v 0 * w 1 ≠ w 0 * v 1)
    (h1 : vectorChart ((U : UnaryMatrix) *ᵥ v) = vectorChart v ∨
      vectorChart ((U : UnaryMatrix) *ᵥ v) = vectorChart w)
    (h2 : vectorChart ((U : UnaryMatrix) *ᵥ w) = vectorChart v ∨
      vectorChart ((U : UnaryMatrix) *ᵥ w) = vectorChart w) :
    PreservesVectorPair (U : UnaryMatrix) v w := by
  have hneq := projective_distinct_mulVec U hd
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact (hneq (homogeneous_collinear_transitive hv
      (collinear_of_vectorChart_eq h1) (collinear_of_vectorChart_eq h2))).elim
  · obtain ⟨a,ha⟩ := exists_smul_of_collinear hv (collinear_of_vectorChart_eq h1)
    obtain ⟨b,hb⟩ := exists_smul_of_collinear hw (collinear_of_vectorChart_eq h2)
    exact Or.inl ⟨a,b,ha,hb⟩
  · obtain ⟨a,ha⟩ := exists_smul_of_collinear hw (collinear_of_vectorChart_eq h1)
    obtain ⟨b,hb⟩ := exists_smul_of_collinear hv (collinear_of_vectorChart_eq h2)
    exact Or.inr ⟨a,b,ha,hb⟩
  · exact (hneq (homogeneous_collinear_transitive hw
      (collinear_of_vectorChart_eq h1) (collinear_of_vectorChart_eq h2))).elim

/-- A finite orbit of a group containing an infinite nonconstant reversible
pencil has at most two rays. Three-ray scalar rigidity proves this directly. -/
theorem finite_orbit_one_or_two (H : Subgroup UnaryMatrixˣ)
    (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hnonconstant : ¬ ∃ c : ℂ, B = c • (A : UnaryMatrix))
    (T : Set ℂ) (hT : T.Infinite) (u : T → UnaryMatrixˣ)
    (hu : ∀ z : T, (u z : UnaryMatrix) = (A : UnaryMatrix) + (z : ℂ) • B)
    (huH : ∀ z : T, u z ∈ H)
    (v : Fin 2 → ℂ) (hv : v ≠ 0) (hf : (groupRayOrbit H v).Finite) :
    (∀ U ∈ H, vectorChart ((U : UnaryMatrix) *ᵥ v) = vectorChart v) ∨
    ∃ W ∈ H, vectorChart ((W : UnaryMatrix) *ᵥ v) ≠ vectorChart v ∧
      ∀ U ∈ H, vectorChart ((U : UnaryMatrix) *ᵥ v) = vectorChart v ∨
        vectorChart ((U : UnaryMatrix) *ᵥ v) = vectorChart ((W : UnaryMatrix) *ᵥ v) := by
  classical
  by_cases hs : ∀ U ∈ H, vectorChart ((U : UnaryMatrix) *ᵥ v) = vectorChart v
  · exact Or.inl hs
  · push_neg at hs
    obtain ⟨W,hW,hWne⟩ := hs
    refine Or.inr ⟨W,hW,hWne,?_⟩
    intro V hV
    by_contra hh
    push_neg at hh
    let vv : Fin 3 → Fin 2 → ℂ := ![v,(W : UnaryMatrix) *ᵥ v,(V : UnaryMatrix) *ᵥ v]
    have hn : ∀ i, vv i ≠ 0 := by
      intro i; fin_cases i
      · exact hv
      · exact unit_mulVec_ne_zero W hv
      · exact unit_mulVec_ne_zero V hv
    have hd : Pairwise (fun i j => vv i 0 * vv j 1 ≠ vv j 0 * vv i 1) := by
      intro i j hij he
      have hc := vectorChart_eq_of_collinear (hn i) (hn j) he
      fin_cases i <;> fin_cases j <;> simp [vv] at hc hij
      all_goals first | exact hWne hc | exact hWne hc.symm | exact hh.1 hc | exact hh.1 hc.symm |
        exact hh.2 hc | exact hh.2 hc.symm
    apply infinite_pencil_no_finite_three_images A B hnonconstant T hT u hu vv hn hd
      (groupRayOrbit H v) hf
    intro z i
    fin_cases i
    · exact ⟨u z,huH z,rfl⟩
    · refine ⟨u z * W,H.mul_mem (huH z) hW,?_⟩
      simp [vv,Matrix.mulVec_mulVec]
    · refine ⟨u z * V,H.mul_mem (huH z) hV,?_⟩
      simp [vv,Matrix.mulVec_mulVec]

/-- Complete finite-orbit conclusion needed by the paper: every finite orbit
forces a common orthogonal invariant pair. Only the actual infinite reversible
pencil is assumed; no inverse of the original filter gadget is smuggled in. -/
theorem physical_finite_orbit_orthogonal_pair_of_pencil (G : Library)
    (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hnonconstant : ¬ ∃ c : ℂ, B = c • (A : UnaryMatrix))
    (T : Set ℂ) (hT : T.Infinite) (u : T → UnaryMatrixˣ)
    (hu : ∀ z : T, (u z : UnaryMatrix) = (A : UnaryMatrix) + (z : ℂ) • B)
    (huH : ∀ z : T, u z ∈ physicalUnaryGroup G)
    (v : Fin 2 → ℂ) (hv : v ≠ 0) (hf : (groupRayOrbit (physicalUnaryGroup G) v).Finite) :
    ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ v 0 * w 1 ≠ w 0 * v 1 ∧ vectorPair v w = 0 ∧
      ∀ U ∈ physicalUnaryGroup G, PreservesVectorPair (U : UnaryMatrix) v w := by
  rcases finite_orbit_one_or_two (physicalUnaryGroup G) A B hnonconstant T hT u hu huH v hv hf with hs | ⟨W,hW,hWne,hpair⟩
  · refine ⟨orthogonalVector v,orthogonalVector_ne_zero hv,orthogonalVector_distinct hv,
      vectorPair_orthogonalVector v,?_⟩
    intro U hU
    exact Or.inl (physical_singleton_orthogonal_pair G v hv hs U hU)
  · let w := (W : UnaryMatrix) *ᵥ v
    have hw : w ≠ 0 := unit_mulVec_ne_zero W hv
    have hd : v 0 * w 1 ≠ w 0 * v 1 := by
      intro he
      exact hWne (vectorChart_eq_of_collinear hv hw he).symm
    have hp : ∀ U ∈ physicalUnaryGroup G, PreservesVectorPair (U : UnaryMatrix) v w := by
      intro U hU
      apply preserves_pair_of_image_charts U v w hv hw hd (hpair U hU)
      have hh := hpair (U * W) ((physicalUnaryGroup G).mul_mem hU hW)
      simpa only [Units.val_mul,← Matrix.mulVec_mulVec] using hh
    refine ⟨w,hw,hd,?_,hp⟩
    exact invariant_pair_orthogonal_of_infinite_physical_pencil G A B hnonconstant
      T hT u hu huH v w hv hw hd hp

end AmplitudeNorm.CoherentUnaryLieRecovery
