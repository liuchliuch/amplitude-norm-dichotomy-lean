import AmplitudeNorm.CoherentUnaryLieRecoveryAccumulation

/-! A genuine accumulation of reversible pencil values is projectively
nontrivial. This connects the geometric parameter-selection problem to the
proved nonzero physical Lie theorem without scalar-center shortcuts. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume ClosedSubgroupLie
open scoped Topology Matrix.Norms.L2Operator

/-- Nonconstant matrix pencils are projectively injective at all parameters. -/
theorem pencil_projectively_injective (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hnonconstant : ¬ ∃ c : ℂ, B = c • (A : UnaryMatrix))
    {z w c : ℂ} (he : (A : UnaryMatrix) + z • B = c • ((A : UnaryMatrix) + w • B)) : z = w := by
  have hs : (z - c * w) • B = (c - 1) • (A : UnaryMatrix) := by
    linear_combination (norm := module) he
  have hcoef : z - c * w = 0 := by
    by_contra hn
    apply hnonconstant
    refine ⟨(z - c * w)⁻¹ * (c - 1), ?_⟩
    simpa [smul_smul,inv_mul_cancel₀ hn] using
      congrArg (fun M : UnaryMatrix => (z - c * w)⁻¹ • M) hs
  have hc : c = 1 := by
    rw [hcoef,zero_smul] at hs
    exact sub_eq_zero.mp ((smul_eq_zero.mp hs.symm).resolve_right (Units.ne_zero A))
  simpa [hc] using sub_eq_zero.mp hcoef

/-- A convergent sequence of reversible pencil values with distinct parameters
produces a nonzero actual tracefree physical Lie direction. The limiting pencil
value only has to be invertible; closedness proves it belongs to the group. -/
theorem physicalUnaryLie_nonzero_of_pencil_accumulation (G : Library)
    (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hnonconstant : ¬ ∃ c : ℂ, B = c • (A : UnaryMatrix))
    (z₀ : ℂ) (v : UnaryMatrixˣ) (hv : (v : UnaryMatrix) = (A : UnaryMatrix) + z₀ • B)
    (z : ℕ → ℂ) (hz : Filter.Tendsto z Filter.atTop (𝓝 z₀)) (hzneq : ∀ n, z n ≠ z₀)
    (havailable : ∀ n, ∃ u ∈ physicalUnaryGroup G,
      (u : UnaryMatrix) = (A : UnaryMatrix) + z n • B) :
    ∃ X ∈ physicalUnaryLie G, X ≠ 0 := by
  choose u hu he using havailable
  have hlim : Filter.Tendsto (fun n => (u n : UnaryMatrix)) Filter.atTop (𝓝 (v : UnaryMatrix)) := by
    have hh : Filter.Tendsto (fun n => (A : UnaryMatrix) + z n • B) Filter.atTop
        (𝓝 ((A : UnaryMatrix) + z₀ • B)) := tendsto_const_nhds.add (hz.smul_const B)
    simpa only [he,hv,Function.comp_def] using hh
  have hvH : v ∈ physicalUnaryGroup G := by
    apply (unit_mem_closure_image_iff _ (isClosed_physicalUnaryGroup G) v).mp
    apply isClosed_closure.mem_of_tendsto hlim
    exact Filter.Eventually.of_forall (fun n => subset_closure ⟨u n,hu n,rfl⟩)
  let w : ℕ → UnaryMatrixˣ := fun n => u n * v⁻¹
  apply physicalUnaryLie_nonzero_of_nonscalar_sequence G w
  · intro n
    exact (physicalUnaryGroup G).mul_mem (hu n) ((physicalUnaryGroup G).inv_mem hvH)
  · have hh := hlim.mul_const (↑(v⁻¹) : UnaryMatrix)
    simpa only [w,Units.val_mul,Units.mul_inv] using hh
  · intro n hscalar
    obtain ⟨c,hc⟩ := hscalar
    have hh := congrArg (fun M : UnaryMatrix => M * (v : UnaryMatrix)) hc
    change ((u n : UnaryMatrix) * (↑(v⁻¹) : UnaryMatrix)) * (v : UnaryMatrix) = _ at hh
    simp only [mul_assoc,Units.inv_mul,mul_one,Matrix.smul_mul,one_mul] at hh
    rw [he n,hv] at hh
    exact hzneq n (pencil_projectively_injective A B hnonconstant hh)

/-- Homogeneous two-coordinate pencils preserve projective distinctions.
No chart at infinity or topology on `Option ℂ` is used. -/
theorem homogeneous_pencil_projectively_injective (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hnonconstant : ¬ ∃ c : ℂ, B = c • (A : UnaryMatrix))
    {s t : Fin 2 → ℂ} {c : ℂ}
    (he : s 0 • (A : UnaryMatrix) + s 1 • B = c • (t 0 • (A : UnaryMatrix) + t 1 • B)) :
    s 0 * t 1 = t 0 * s 1 := by
  have hs : (s 1 - c * t 1) • B = (c * t 0 - s 0) • (A : UnaryMatrix) := by
    linear_combination (norm := module) he
  have hcoef : s 1 - c * t 1 = 0 := by
    by_contra hn
    apply hnonconstant
    refine ⟨(s 1 - c * t 1)⁻¹ * (c * t 0 - s 0), ?_⟩
    simpa [smul_smul,inv_mul_cancel₀ hn] using
      congrArg (fun M : UnaryMatrix => (s 1 - c * t 1)⁻¹ • M) hs
  have hcoef0 : c * t 0 - s 0 = 0 := by
    rw [hcoef,zero_smul] at hs
    exact (smul_eq_zero.mp hs.symm).resolve_right (Units.ne_zero A)
  have h0 : s 0 = c * t 0 := (sub_eq_zero.mp hcoef0).symm
  have h1 : s 1 = c * t 1 := sub_eq_zero.mp hcoef
  rw [h0,h1]
  ring

/-- Homogeneous version of the actual accumulation bridge. It accepts ordinary
convergence of nonzero vector representatives, including limits on the infinity
ray. Sphere compactness may supply the representatives upstream. -/
theorem physicalUnaryLie_nonzero_of_homogeneous_accumulation (G : Library)
    (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hnonconstant : ¬ ∃ c : ℂ, B = c • (A : UnaryMatrix))
    (s₀ : Fin 2 → ℂ) (v : UnaryMatrixˣ)
    (hv : (v : UnaryMatrix) = s₀ 0 • (A : UnaryMatrix) + s₀ 1 • B)
    (s : ℕ → Fin 2 → ℂ) (hs : Filter.Tendsto s Filter.atTop (𝓝 s₀))
    (hsneq : ∀ n, s n 0 * s₀ 1 ≠ s₀ 0 * s n 1)
    (havailable : ∀ n, ∃ u ∈ physicalUnaryGroup G,
      (u : UnaryMatrix) = s n 0 • (A : UnaryMatrix) + s n 1 • B) :
    ∃ X ∈ physicalUnaryLie G, X ≠ 0 := by
  choose u hu he using havailable
  have hs0 := ((continuous_apply 0).tendsto s₀).comp hs
  have hs1 := ((continuous_apply 1).tendsto s₀).comp hs
  have hlim : Filter.Tendsto (fun n => (u n : UnaryMatrix)) Filter.atTop (𝓝 (v : UnaryMatrix)) := by
    have hh := (hs0.smul_const (A : UnaryMatrix)).add (hs1.smul_const B)
    simpa only [he,hv,Function.comp_def] using hh
  have hvH : v ∈ physicalUnaryGroup G := by
    apply (unit_mem_closure_image_iff _ (isClosed_physicalUnaryGroup G) v).mp
    apply isClosed_closure.mem_of_tendsto hlim
    exact Filter.Eventually.of_forall (fun n => subset_closure ⟨u n,hu n,rfl⟩)
  let w : ℕ → UnaryMatrixˣ := fun n => u n * v⁻¹
  apply physicalUnaryLie_nonzero_of_nonscalar_sequence G w
  · intro n
    exact (physicalUnaryGroup G).mul_mem (hu n) ((physicalUnaryGroup G).inv_mem hvH)
  · have hh := hlim.mul_const (↑(v⁻¹) : UnaryMatrix)
    simpa only [w,Units.val_mul,Units.mul_inv] using hh
  · intro n hscalar
    obtain ⟨c,hc⟩ := hscalar
    have hh := congrArg (fun M : UnaryMatrix => M * (v : UnaryMatrix)) hc
    change ((u n : UnaryMatrix) * (↑(v⁻¹) : UnaryMatrix)) * (v : UnaryMatrix) = _ at hh
    simp only [mul_assoc,Units.inv_mul,mul_one,Matrix.smul_mul,one_mul] at hh
    rw [he n,hv] at hh
    exact hsneq n (homogeneous_pencil_projectively_injective A B hnonconstant hh)

/-- Avoiding finitely many projective exceptional directions is open at a
nonexceptional representative. This is a determinant test in ℂ², not a claim
about a discrete point added to an affine chart. -/
theorem eventually_avoid_finite_directions (F : Set (Fin 2 → ℂ)) (hF : F.Finite)
    (s : ℕ → Fin 2 → ℂ) {s₀ : Fin 2 → ℂ} (hs : Filter.Tendsto s Filter.atTop (𝓝 s₀))
    (havoid : ∀ v ∈ F, s₀ 0 * v 1 ≠ v 0 * s₀ 1) :
    ∀ᶠ n in Filter.atTop, ∀ v ∈ F, s n 0 * v 1 ≠ v 0 * s n 1 := by
  apply (Filter.eventually_all_finite hF).mpr
  intro v hv
  have h0 := ((continuous_apply 0).tendsto s₀).comp hs
  have h1 := ((continuous_apply 1).tendsto s₀).comp hs
  have hh := (h0.mul_const (v 1)).sub (h1.const_mul (v 0))
  exact (hh.eventually_ne (sub_ne_zero.mpr (havoid v hv))).mono
    (fun n hn => sub_ne_zero.mp hn)

/-- A generic homogeneous contraction compiler only has to work off finitely
many exceptional directions. Once the limit avoids them, the physical nonzero
Lie conclusion follows automatically after discarding an initial finite prefix. -/
theorem physicalUnaryLie_nonzero_of_generic_homogeneous_accumulation (G : Library)
    (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hnonconstant : ¬ ∃ c : ℂ, B = c • (A : UnaryMatrix))
    (s₀ : Fin 2 → ℂ) (v : UnaryMatrixˣ)
    (hv : (v : UnaryMatrix) = s₀ 0 • (A : UnaryMatrix) + s₀ 1 • B)
    (s : ℕ → Fin 2 → ℂ) (hs : Filter.Tendsto s Filter.atTop (𝓝 s₀))
    (hsneq : ∀ n, s n 0 * s₀ 1 ≠ s₀ 0 * s n 1)
    (F : Set (Fin 2 → ℂ)) (hF : F.Finite)
    (havoid : ∀ w ∈ F, s₀ 0 * w 1 ≠ w 0 * s₀ 1)
    (hcompile : ∀ n, (∀ w ∈ F, s n 0 * w 1 ≠ w 0 * s n 1) →
      ∃ u ∈ physicalUnaryGroup G, (u : UnaryMatrix) = s n 0 • (A : UnaryMatrix) + s n 1 • B) :
    ∃ X ∈ physicalUnaryLie G, X ≠ 0 := by
  have hgood := eventually_avoid_finite_directions F hF s hs havoid
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hgood
  apply physicalUnaryLie_nonzero_of_homogeneous_accumulation G A B hnonconstant s₀ v hv
    (fun n => s (n + N))
  · exact hs.comp (Filter.tendsto_add_atTop_nat N)
  · intro n; exact hsneq _
  · intro n; exact hcompile _ (hN _ (by omega))

end AmplitudeNorm.CoherentUnaryLieRecovery
