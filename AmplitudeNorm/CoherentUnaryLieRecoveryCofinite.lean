import AmplitudeNorm.CoherentUnaryLieRecoveryPhysical

/-! Extension of cofinite complex-parameter reversible availability. This does
not promote an infinite real parameter set to complex availability. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume ClosedSubgroupLie
open scoped Topology Matrix.Norms.L2Operator

/-- Relative closedness of a matrix group removes finite complex parameter
exceptions at every invertible value of a continuous matrix family. -/
theorem closed_group_mem_of_cofinite_curve (H : Subgroup UnaryMatrixˣ)
    (hH : IsClosed (H : Set UnaryMatrixˣ)) (f : ℂ → UnaryMatrix) (hf : Continuous f)
    (F : Set ℂ) (hF : F.Finite)
    (hgen : ∀ z : ℂ, z ∉ F → ∀ u : UnaryMatrixˣ, (u : UnaryMatrix) = f z → u ∈ H)
    (z : ℂ) (u : UnaryMatrixˣ) (hu : (u : UnaryMatrix) = f z) : u ∈ H := by
  have hdet : (f z).det ≠ 0 := by
    rw [← hu]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp u.isUnit)
  have hnear : ∀ᶠ w in 𝓝 z, (f w).det ≠ 0 := hf.matrix_det.continuousAt.eventually_ne hdet
  have hnot : ∀ᶠ w in 𝓝[≠] z, w ∉ F :=
    hF.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite z)
  have hmem : ∀ᶠ w in 𝓝[≠] z, f w ∈ closure (unitImage H : Set UnaryMatrix) := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,hnot] with w hw hn
    have hunit : IsUnit (f w) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hw)
    obtain ⟨v,hv⟩ := hunit
    apply subset_closure
    exact ⟨v,hgen w hn v hv,hv⟩
  have hlimit : f z ∈ closure (unitImage H : Set UnaryMatrix) :=
    isClosed_closure.mem_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hmem
  apply (unit_mem_closure_image_iff H hH u).mp
  rwa [hu]

/-- Cofinite complex availability is sufficient to put every reversible pencil
member in the original closed group, including exceptional parameter values. -/
theorem closed_group_pencil_mem_of_cofinite (H : Subgroup UnaryMatrixˣ)
    (hH : IsClosed (H : Set UnaryMatrixˣ)) (A B : UnaryMatrix)
    (F : Set ℂ) (hF : F.Finite)
    (hgen : ∀ z : ℂ, z ∉ F → ∀ u : UnaryMatrixˣ,
      (u : UnaryMatrix) = A + z • B → u ∈ H) :
    ∀ z : ℂ, ∀ u : UnaryMatrixˣ, (u : UnaryMatrix) = A + z • B → u ∈ H :=
  closed_group_mem_of_cofinite_curve H hH (fun z => A + z • B)
    (continuous_const.add (continuous_id.smul continuous_const)) F hF hgen

/-- Actual physical group normalization is therefore available on all reversible
pencil parameters once the physical compiler supplies a cofinite complex set. -/
theorem physical_pencil_normalizes_of_cofinite (G : Library) (A B : UnaryMatrix)
    (F : Set ℂ) (hF : F.Finite)
    (hgen : ∀ z : ℂ, z ∉ F → ∀ u : UnaryMatrixˣ,
      (u : UnaryMatrix) = A + z • B → u ∈ physicalUnaryGroup G) :
    ∀ z : ℂ, ∀ u : UnaryMatrixˣ, (u : UnaryMatrix) = A + z • B →
      ∀ M ∈ physicalUnaryLie G, unaryConj u M ∈ physicalUnaryLie G := by
  intro z u hu M hM
  exact physicalUnaryLie_normalized G u
    (closed_group_pencil_mem_of_cofinite _ (isClosed_physicalUnaryGroup G) A B F hF hgen z u hu) hM

/-- The compact branch is excluded using cofinite complex physical availability,
not an unjustified all-parameter premise or infinitude of rays alone. -/
theorem physical_compact_excluded_of_cofinite_pencil (G : Library)
    (hK : skewDirections (physicalUnaryLie G) = ⊤) (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hnonconstant : ¬ ∃ z : ℂ, B = z • (A : UnaryMatrix))
    (F : Set ℂ) (hF : F.Finite)
    (hgen : ∀ z : ℂ, z ∉ F → ∀ u : UnaryMatrixˣ,
      (u : UnaryMatrix) = (A : UnaryMatrix) + z • B → u ∈ physicalUnaryGroup G) :
    hermitianDirections (physicalUnaryLie G) ≠ ⊥ :=
  compact_lie_excluded_by_pencil _ (physicalUnaryLie_adjoint_stable G)
    (physicalUnaryLie_tracefree G) hK A B hnonconstant
    (physical_pencil_normalizes_of_cofinite G A B F hF hgen)

end AmplitudeNorm.CoherentUnaryLieRecovery
