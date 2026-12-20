import AmplitudeNorm.CoherentUnaryLieRecoverySmallOrbit

/-! Moving a sphere accumulation point away from finitely many exceptional
projective directions. All topology is on ordinary vectors, not chart labels. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume
open scoped Topology

theorem vectorChart_eq_of_collinear {s t : Fin 2 → ℂ} (hs : s ≠ 0) (ht : t ≠ 0)
    (he : s 0 * t 1 = t 0 * s 1) : vectorChart s = vectorChart t := by
  by_cases h0 : s 0 = 0
  · have h1 : s 1 ≠ 0 := by
      intro h; apply hs; ext i; fin_cases i <;> simp [h0,h]
    have ht0 : t 0 = 0 := (mul_eq_zero.mp (by simpa [h0] using he.symm)).resolve_right h1
    simp [vectorChart,ProjectiveGrid.chart,h0,ht0]
  · have ht0 : t 0 ≠ 0 := by
      intro h
      have ht1 : t 1 = 0 := (mul_eq_zero.mp (by simpa [h] using he)).resolve_left h0
      apply ht; ext i; fin_cases i <;> simp [h,ht1]
    simp only [vectorChart,ProjectiveGrid.chart,h0,ht0,ite_false,Option.some.injEq]
    apply (div_eq_div_iff h0 ht0).mpr
    simpa [mul_comm] using he.symm

/-- An infinite orbit can move any nonzero representative off finitely many
exceptional rays; zero vectors are forbidden as exceptional representatives. -/
theorem infinite_orbit_avoids_finite_directions (H : Subgroup UnaryMatrixˣ)
    (r : Fin 2 → ℂ) (hr : r ≠ 0) (hi : (groupRayOrbit H r).Infinite)
    (F : Set (Fin 2 → ℂ)) (hF : F.Finite) (hFn : ∀ w ∈ F, w ≠ 0) :
    ∃ U ∈ H, ∀ w ∈ F,
      ((U : UnaryMatrix) *ᵥ r) 0 * w 1 ≠ w 0 * ((U : UnaryMatrix) *ᵥ r) 1 := by
  obtain ⟨q,hq,hnot⟩ := hi.exists_notMem_finite (hF.image vectorChart)
  obtain ⟨U,hU,rfl⟩ := hq
  refine ⟨U,hU,?_⟩
  intro w hw he
  apply hnot
  refine ⟨w,hw,?_⟩
  apply (vectorChart_eq_of_collinear ?_ (hFn w hw) he).symm
  intro hz
  apply hr
  have hh := congrArg (fun v => (↑(U⁻¹) : UnaryMatrix) *ᵥ v) hz
  simpa only [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec,Matrix.mulVec_zero] using hh

/-- Sphere compactness, an infinite orbit of the limiting ray, and a generic
physical contraction compiler together yield a nonzero tracefree physical Lie
algebra. The compiler is required on transported available representatives;
no inference from infinite available rays to all complex parameters is made. -/
theorem physicalUnaryLie_nonzero_of_infinite_orbits (G : Library)
    (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hnonconstant : ¬ ∃ c : ℂ, B = c • (A : UnaryMatrix))
    (s : ℕ → Fin 2 → ℂ) (hnorm : ∀ n, ‖s n‖ = 1)
    (hdistinct : Pairwise (fun m n => s m 0 * s n 1 ≠ s n 0 * s m 1))
    (horbit : ∀ r : Fin 2 → ℂ, r ≠ 0 → (groupRayOrbit (physicalUnaryGroup G) r).Infinite)
    (F : Set (Fin 2 → ℂ)) (hF : F.Finite) (hFn : ∀ w ∈ F, w ≠ 0)
    (hinvert : ∀ t : Fin 2 → ℂ, t ≠ 0 →
      (∀ w ∈ F, t 0 * w 1 ≠ w 0 * t 1) →
      IsUnit (t 0 • (A : UnaryMatrix) + t 1 • B))
    (hcompile : ∀ U ∈ physicalUnaryGroup G, ∀ n,
      (∀ w ∈ F, ((U : UnaryMatrix) *ᵥ s n) 0 * w 1 ≠
        w 0 * ((U : UnaryMatrix) *ᵥ s n) 1) →
      ∃ u ∈ physicalUnaryGroup G, (u : UnaryMatrix) =
        ((U : UnaryMatrix) *ᵥ s n) 0 • (A : UnaryMatrix) +
        ((U : UnaryMatrix) *ᵥ s n) 1 • B) :
    ∃ X ∈ physicalUnaryLie G, X ≠ 0 := by
  obtain ⟨r,hr,φ,hφ,hlim,hsep⟩ := projective_sphere_subsequence s hnorm hdistinct
  obtain ⟨U,hU,havoid⟩ := infinite_orbit_avoids_finite_directions
    (physicalUnaryGroup G) r hr (horbit r hr) F hF hFn
  have hUr : (U : UnaryMatrix) *ᵥ r ≠ 0 := by
    intro hz
    apply hr
    have hh := congrArg (fun v => (↑(U⁻¹) : UnaryMatrix) *ᵥ v) hz
    simpa only [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec,Matrix.mulVec_zero] using hh
  obtain ⟨v,hv⟩ := hinvert _ hUr havoid
  have hm := moved_projective_sequence U (s ∘ φ) hlim hsep
  apply physicalUnaryLie_nonzero_of_generic_homogeneous_accumulation G A B hnonconstant
    ((U : UnaryMatrix) *ᵥ r) v hv (fun n => (U : UnaryMatrix) *ᵥ s (φ n))
    hm.1 hm.2 F hF havoid
  intro n hn
  exact hcompile U hU (φ n) hn

/-- A reversible positive filter and one genuinely nonmonomial reversible
operation exclude every finite projective orbit. This separates the algebraic
orbit argument from the still-required native-gate obstruction. -/
theorem physical_all_orbits_infinite_of_nonmonomial (G : Library)
    (D : UnaryMatrixˣ) (hD : D ∈ physicalUnaryGroup G)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hd : (D : UnaryMatrix) = Matrix.diagonal ![(a : ℂ),(b : ℂ)])
    (V : UnaryMatrixˣ) (hV : V ∈ physicalUnaryGroup G)
    (hVnon : ¬ (((V : UnaryMatrix) 0 1 = 0 ∧ (V : UnaryMatrix) 1 0 = 0) ∨
      ((V : UnaryMatrix) 0 0 = 0 ∧ (V : UnaryMatrix) 1 1 = 0))) :
    ∀ r : Fin 2 → ℂ, r ≠ 0 → (groupRayOrbit (physicalUnaryGroup G) r).Infinite := by
  intro r hr hf
  exact hVnon (finite_orbit_implies_common_monomial (physicalUnaryGroup G)
    (physicalUnaryGroup_adjoint G) D hD a b ha hb hab hd r hr hf V hV)

end AmplitudeNorm.CoherentUnaryLieRecovery
