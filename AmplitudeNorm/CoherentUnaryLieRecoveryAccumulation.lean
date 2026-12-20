import AmplitudeNorm.CoherentUnaryLieRecoveryPhysical
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Sequences

/-! Projectively nontrivial accumulation must be separated from scalar motion.
The analytic bridge below extracts genuine exponential generators from small
matrix logarithms, rather than assuming a closed-subgroup theorem. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume ClosedSubgroupLie
open scoped Topology Matrix.Norms.L2Operator
noncomputable local instance accumulationNormedAlgebraRat : NormedAlgebra ℚ UnaryMatrix := NormedAlgebra.restrictScalars ℚ ℂ UnaryMatrix

/-- Exponentials with their actual inverse, not an abstract integrability witness. -/
def matrixExpUnit (X : UnaryMatrix) : UnaryMatrixˣ where
  val := NormedSpace.exp X
  inv := NormedSpace.exp (-X)
  val_inv := by rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right]; simp
  inv_val := by rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_left]; simp

theorem matrixExpUnit_zpow (X : UnaryMatrix) (k : ℤ) :
    ((matrixExpUnit X ^ k : UnaryMatrixˣ) : UnaryMatrix) = NormedSpace.exp ((k : ℝ) • X) := by
  obtain ⟨n,rfl | rfl⟩ := k.eq_nat_or_neg
  · simp only [zpow_natCast,Units.val_pow_eq_pow_val, matrixExpUnit,Units.val_mk,Int.cast_natCast]
    rw [← NormedSpace.exp_nsmul, Nat.cast_smul_eq_nsmul ℝ]
  · rw [_root_.zpow_neg,zpow_natCast,← inv_pow,Units.val_pow_eq_pow_val]
    change NormedSpace.exp (-X) ^ n = _
    rw [← NormedSpace.exp_nsmul]
    simp [Nat.cast_smul_eq_nsmul ℝ, neg_smul,smul_neg]

/-- Integer rounding at a shrinking mesh has error at most one mesh step. -/
theorem floor_mesh_error (t r : ℝ) (hr : 0 < r) :
    |(⌊t / r⌋ : ℝ) * r - t| ≤ r := by
  have hl := (Int.floor_le (t / r))
  have hu := (Int.lt_floor_add_one (t / r))
  have hl' : (⌊t / r⌋ : ℝ) * r ≤ t := (le_div_iff₀ hr).mp hl
  have hu' : t < ((⌊t / r⌋ : ℝ) + 1) * r := (div_lt_iff₀ hr).mp hu
  rw [abs_of_nonpos (sub_nonpos.mpr hl')]
  linarith

/-- A limit of normalized small logarithms in a closed group is an actual
exponential generator. The proof uses integer powers and explicit rounding. -/
theorem generator_of_normalized_small_logs (H : Subgroup UnaryMatrixˣ)
    (hH : IsClosed (H : Set UnaryMatrixˣ)) (Y : ℕ → UnaryMatrix)
    (hYn : ∀ n, Y n ≠ 0) (hY : Filter.Tendsto Y Filter.atTop (𝓝 0))
    (hmem : ∀ n, matrixExpUnit (Y n) ∈ H) {X : UnaryMatrix}
    (hdir : Filter.Tendsto (fun n => ‖Y n‖⁻¹ • Y n) Filter.atTop (𝓝 X)) :
    X ∈ closedMatrixLieSubalgebra H hH := by
  change ∀ t : ℝ, NormedSpace.exp (t • X) ∈ (unitImage H).topologicalClosure
  intro t
  let k : ℕ → ℤ := fun n => ⌊t / ‖Y n‖⌋
  have hnorm : Filter.Tendsto (fun n => ‖Y n‖) Filter.atTop (𝓝 0) := by simpa using hY.norm
  have hcoef : Filter.Tendsto (fun n => (k n : ℝ) * ‖Y n‖) Filter.atTop (𝓝 t) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) _ hnorm
    intro n
    exact floor_mesh_error t ‖Y n‖ (norm_pos_iff.mpr (hYn n))
  have ht : Filter.Tendsto (fun n => (k n : ℝ) • Y n) Filter.atTop (𝓝 (t • X)) := by
    convert hcoef.smul hdir using 1
    funext n
    simp [smul_smul, mul_assoc, norm_ne_zero_iff.mpr (hYn n)]
  apply isClosed_closure.mem_of_tendsto (NormedSpace.exp_continuous.tendsto _ |>.comp ht)
  apply Filter.Eventually.of_forall
  intro n
  apply subset_closure
  exact ⟨matrixExpUnit (Y n) ^ k n, H.zpow_mem (hmem n) (k n), matrixExpUnit_zpow _ _⟩

/-- Nonzero tracefree logarithms accumulating at zero yield a nonzero tracefree
Lie generator. Finite-dimensional compactness supplies the missing direction. -/
theorem nonzero_generator_of_small_tracefree_logs (H : Subgroup UnaryMatrixˣ)
    (hH : IsClosed (H : Set UnaryMatrixˣ)) (Y : ℕ → UnaryMatrix)
    (hYn : ∀ n, Y n ≠ 0) (hY : Filter.Tendsto Y Filter.atTop (𝓝 0))
    (htrace : ∀ n, (Y n).trace = 0) (hmem : ∀ n, matrixExpUnit (Y n) ∈ H) :
    ∃ X : UnaryMatrix, X ∈ closedMatrixLieSubalgebra H hH ∧ X.trace = 0 ∧ X ≠ 0 := by
  have hunit : ∀ n, ‖Y n‖⁻¹ • Y n ∈ Metric.sphere (0 : UnaryMatrix) 1 := by
    intro n
    simp [Metric.mem_sphere, norm_smul, norm_ne_zero_iff.mpr (hYn n)]
  obtain ⟨X,hX,φ,hφ,hdir⟩ := (isCompact_sphere (0 : UnaryMatrix) 1).tendsto_subseq hunit
  refine ⟨X, ?_, ?_, ?_⟩
  · apply generator_of_normalized_small_logs H hH (Y ∘ φ)
      (fun n => hYn (φ n)) (hY.comp hφ.tendsto_atTop) (fun n => hmem (φ n))
    exact hdir
  · have hc : IsClosed {M : UnaryMatrix | M.trace = 0} :=
      isClosed_eq continuous_id.matrix_trace continuous_const
    apply hc.mem_of_tendsto hdir
    exact Filter.Eventually.of_forall (fun n => by simp [Function.comp_def, htrace])
  · have hn : ‖X‖ = 1 := by simpa [Metric.mem_sphere] using hX
    intro hz
    simp [hz] at hn

/-- A local matrix logarithm obtained from the actual inverse function theorem. -/
theorem exists_local_matrix_log : ∃ log : UnaryMatrix → UnaryMatrix,
    Filter.Tendsto log (𝓝 1) (𝓝 0) ∧
    ∀ᶠ M : UnaryMatrix in 𝓝 1, NormedSpace.exp (log M) = M := by
  have hf : HasStrictFDerivAt (NormedSpace.exp : UnaryMatrix → UnaryMatrix)
      ((ContinuousLinearEquiv.refl ℝ UnaryMatrix) : UnaryMatrix →L[ℝ] UnaryMatrix) 0 :=
    hasStrictFDerivAt_exp_zero
  refine ⟨hf.localInverse NormedSpace.exp (ContinuousLinearEquiv.refl ℝ UnaryMatrix) 0, ?_, ?_⟩
  · simpa using hf.localInverse_tendsto
  · simpa using hf.eventually_right_inverse

/-- The scalar trace projection is continuous and exactly trace zero. -/
def tracefreePart (M : UnaryMatrix) : UnaryMatrix := M - (M.trace / 2) • 1

theorem continuous_tracefreePart : Continuous tracefreePart :=
  continuous_id.sub ((continuous_id.matrix_trace.div_const 2).smul continuous_const)

@[simp] theorem trace_tracefreePart (M : UnaryMatrix) : (tracefreePart M).trace = 0 := by
  simp [tracefreePart,Matrix.trace_sub,Matrix.trace_smul]

@[simp] theorem tracefreePart_zero : tracefreePart 0 = 0 := by simp [tracefreePart]

theorem matrix_exp_scalar (c : ℂ) :
    NormedSpace.exp (c • (1 : UnaryMatrix)) = NormedSpace.exp c • (1 : UnaryMatrix) := by
  simpa [Algebra.algebraMap_eq_smul_one] using
    (NormedSpace.algebraMap_exp_comm (𝔸 := UnaryMatrix) c).symm

/-- Scalar saturation permits trace removal from a single group logarithm,
without assuming that logarithm itself is already a Lie generator. -/
theorem exp_tracefreePart_mem (H : Subgroup UnaryMatrixˣ)
    (hscalar : ∀ c : ℂ, matrixExpUnit (c • (1 : UnaryMatrix)) ∈ H)
    {M : UnaryMatrix} (hM : matrixExpUnit M ∈ H) : matrixExpUnit (tracefreePart M) ∈ H := by
  have he : matrixExpUnit (tracefreePart M) = matrixExpUnit M * matrixExpUnit (-(M.trace / 2) • 1) := by
    apply Units.ext
    change NormedSpace.exp (M - (M.trace / 2) • 1) = _
    rw [sub_eq_add_neg, ← neg_smul, NormedSpace.exp_add_of_commute ((Commute.one_right M).smul_right _)]
    rfl
  rw [he]
  exact H.mul_mem hM (hscalar _)

/-- Genuinely non-scalar group elements approaching identity force nonzero
tracefree Lie. Scalar motion alone is explicitly excluded. -/
theorem nonzero_tracefreeLie_of_nonscalar_sequence (H : Subgroup UnaryMatrixˣ)
    (hH : IsClosed (H : Set UnaryMatrixˣ))
    (hscalar : ∀ c : ℂ, matrixExpUnit (c • (1 : UnaryMatrix)) ∈ H)
    (u : ℕ → UnaryMatrixˣ) (hu : ∀ n, u n ∈ H)
    (hlim : Filter.Tendsto (fun n => (u n : UnaryMatrix)) Filter.atTop (𝓝 1))
    (hnonscalar : ∀ n, ¬ ∃ c : ℂ, (u n : UnaryMatrix) = c • 1) :
    ∃ X : UnaryMatrix, X ∈ closedMatrixLieSubalgebra H hH ∧ X.trace = 0 ∧ X ≠ 0 := by
  obtain ⟨log,hlog,hinv⟩ := exists_local_matrix_log
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hlim.eventually hinv)
  let Y : ℕ → UnaryMatrix := fun n => log (u (n + N) : UnaryMatrix)
  have he (n : ℕ) : NormedSpace.exp (Y n) = (u (n + N) : UnaryMatrix) := hN _ (by omega)
  have hY : Filter.Tendsto Y Filter.atTop (𝓝 0) :=
    hlog.comp (hlim.comp (Filter.tendsto_add_atTop_nat N))
  apply nonzero_generator_of_small_tracefree_logs H hH (fun n => tracefreePart (Y n))
  · intro n hz
    have hscalarY : Y n = ((Y n).trace / 2) • (1 : UnaryMatrix) := sub_eq_zero.mp hz
    apply hnonscalar (n + N)
    refine ⟨NormedSpace.exp ((Y n).trace / 2), ?_⟩
    calc
      _ = NormedSpace.exp (Y n) := (he n).symm
      _ = NormedSpace.exp (((Y n).trace / 2) • (1 : UnaryMatrix)) := congrArg NormedSpace.exp hscalarY
      _ = _ := matrix_exp_scalar _
  · simpa [Function.comp_def] using continuous_tracefreePart.tendsto 0 |>.comp hY
  · intro n; exact trace_tracefreePart _
  · intro n
    apply exp_tracefreePart_mem H hscalar
    have heU : matrixExpUnit (Y n) = u (n + N) := Units.ext (he n)
    rw [heU]
    exact hu _

/-- Scalar exponential membership is already available in the actual physical
reversible group; it is not a new scalar-saturation hypothesis. -/
theorem physical_scalarExpUnit_mem (G : Library) (c : ℂ) :
    matrixExpUnit (c • (1 : UnaryMatrix)) ∈ physicalUnaryGroup G := by
  have hc (d : ℂ) : NormedSpace.exp (d • (1 : UnaryMatrix)) ∈ physicalUnaryClosure G := by
    change unaryToPhysical (NormedSpace.exp (d • (1 : UnaryMatrix))) ∈
      PhysicalFlowClosure.physicalClosure G 1
    rw [unaryToPhysical_exp]
    have hd : unaryToPhysical (d • (1 : UnaryMatrix)) = d • (1 : QMatrix 1) := by
      change d • unaryToPhysical 1 = _
      rw [map_one]
    rw [hd]
    simpa using physical_scalar_generator G d (1 : ℝ)
  constructor
  · exact hc c
  · change NormedSpace.exp (-(c • (1 : UnaryMatrix))) ∈ physicalUnaryClosure G
    simpa only [neg_smul] using hc (-c)

/-- The complete actual physical nonzero-Lie interface. The input must be a
non-scalar sequence approaching identity, so the always-present scalar center
cannot provide a spurious projective nondiscreteness argument. -/
theorem physicalUnaryLie_nonzero_of_nonscalar_sequence (G : Library)
    (u : ℕ → UnaryMatrixˣ) (hu : ∀ n, u n ∈ physicalUnaryGroup G)
    (hlim : Filter.Tendsto (fun n => (u n : UnaryMatrix)) Filter.atTop (𝓝 1))
    (hnonscalar : ∀ n, ¬ ∃ c : ℂ, (u n : UnaryMatrix) = c • 1) :
    ∃ X ∈ physicalUnaryLie G, X ≠ 0 := by
  obtain ⟨X,hX,htrace,hXn⟩ := nonzero_tracefreeLie_of_nonscalar_sequence
    (physicalUnaryGroup G) (isClosed_physicalUnaryGroup G)
    (physical_scalarExpUnit_mem G) u hu hlim hnonscalar
  exact ⟨X,(physicalUnaryLie_iff_closedGroup G X).mpr ⟨hX,htrace⟩,hXn⟩

end AmplitudeNorm.CoherentUnaryLieRecovery
