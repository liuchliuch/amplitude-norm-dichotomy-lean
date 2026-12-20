import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Actual exponential-generator Lie algebras, with a proved noncommutative Trotter
formula and conjugation-derivative bracket closure. Relatively closed subgroups of GL
are handled using the open embedding of units, without assuming ambient closedness. -/
namespace AmplitudeNorm.ClosedSubgroupLie
open scoped Topology
open Asymptotics
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

noncomputable local instance : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A

/-- Actual analytic one-parameter exponential membership. -/
def IsGenerator (H : Submonoid A) (X : A) : Prop :=
  ∀ t : ℝ, NormedSpace.exp (t • X) ∈ H

 theorem zero_generator (H : Submonoid A) : IsGenerator H 0 := by
  intro t
  simpa using H.one_mem

 theorem smul_generator {H : Submonoid A} {X : A}
    (hX : IsGenerator H X) (c : ℝ) : IsGenerator H (c • X) := by
  intro t
  simpa [smul_smul] using hX (t * c)

 theorem neg_generator {H : Submonoid A} {X : A}
    (hX : IsGenerator H X) : IsGenerator H (-X) := by
  simpa using smul_generator hX (-1)

/-- Addition currently proved without a limit theorem only for commuting generators. -/
 theorem add_generator_of_commute {H : Submonoid A} {X Y : A}
    (hX : IsGenerator H X) (hY : IsGenerator H Y) (hXY : Commute X Y) :
    IsGenerator H (X + Y) := by
  intro t
  rw [smul_add, NormedSpace.exp_add_of_commute ((hXY.smul_left t).smul_right t)]
  exact H.mul_mem (hX t) (hY t)

/-- Exponential generators form a closed subset when the ambient matrix set is closed. -/
 theorem isClosed_generators (H : Submonoid A) (hH : IsClosed (H : Set A)) :
    IsClosed {X : A | IsGenerator H X} := by
  have heq : {X : A | IsGenerator H X} =
      ⋂ t : ℝ, (fun X : A => NormedSpace.exp (t • X)) ⁻¹' (H : Set A) := by
    ext X
    simp [IsGenerator]
  rw [heq]
  exact isClosed_iInter fun t => hH.preimage
    (NormedSpace.exp_continuous.comp (continuous_const.smul continuous_id))

/-- Exact noncommutative telescoping recursion, the basic product-error identity. -/
 theorem pow_sub_pow_step (x y : A) (m : ℕ) :
    x ^ (m + 1) - y ^ (m + 1) =
      (x ^ m - y ^ m) * x + y ^ m * (x - y) := by
  simp only [pow_succ]
  noncomm_ring

/-- A finite-step error estimate requiring no commutation. -/
 theorem norm_pow_sub_pow_step (x y : A) (m : ℕ) :
    ‖x ^ (m + 1) - y ^ (m + 1)‖ ≤
      ‖x ^ m - y ^ m‖ * ‖x‖ + ‖y‖ ^ m * ‖x - y‖ := by
  rw [pow_sub_pow_step]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _)
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le _ _) (norm_nonneg _))))

/-- Uniform finite-iteration stability bound, valid without commutation. -/
theorem norm_pow_sub_pow_bound (x y : A) (r : ℝ) (hr : 1 ≤ r)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (m : ℕ) :
    ‖x ^ m - y ^ m‖ ≤ (m : ℝ) * r ^ m * ‖x - y‖ := by
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      ‖x ^ (m + 1) - y ^ (m + 1)‖ ≤
          ‖x ^ m - y ^ m‖ * ‖x‖ + ‖y‖ ^ m * ‖x - y‖ :=
        norm_pow_sub_pow_step x y m
      _ ≤ ((m : ℝ) * r ^ m * ‖x - y‖) * r + r ^ m * ‖x - y‖ := by
        gcongr
      _ ≤ ((m : ℝ) * r ^ m * ‖x - y‖) * r + r ^ m * ‖x - y‖ * r := by
        exact add_le_add le_rfl
          (le_mul_of_one_le_right (mul_nonneg (pow_nonneg hr0 m) (norm_nonneg (x - y))) hr)
      _ = ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) * ‖x - y‖ := by
        simp only [Nat.cast_add, Nat.cast_one, pow_succ]
        ring

/-- Genuine quadratic analytic remainder in any real Banach algebra. -/
theorem exp_remainder_isBigO :
    (fun X : A => NormedSpace.exp X - (1 + X)) =O[𝓝 0] (fun X => ‖X‖ ^ 2) := by
  have h := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := A)).isBigO_sub_partialSum_pow 2
  simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
    NormedSpace.expSeries_apply_eq] using h

/-- The exponential growth bound needed for uniform control of short products. -/
theorem norm_exp_le (X : A) : ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  apply (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X)).trans
  apply Summable.tsum_le_tsum
  · intro k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (norm_pow_le X k) (inv_nonneg.mpr (Nat.cast_nonneg _))
  · exact NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) X
  · exact NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖X‖

theorem exp_smul_remainder_isBigO (X : A) :
    (fun t : ℝ => NormedSpace.exp (t • X) - (1 + t • X)) =O[𝓝 0]
      (fun t => t ^ 2) := by
  have ht : Filter.Tendsto (fun t : ℝ => t • X) (𝓝 0) (𝓝 (0 : A)) := by
    have hc : Continuous (fun t : ℝ => t • X) := by fun_prop
    simpa using hc.tendsto (0 : ℝ)
  have h := (exp_remainder_isBigO (A := A)).comp_tendsto ht
  have hg : (fun t : ℝ => ‖t • X‖ ^ 2) =O[𝓝 0] (fun t => t ^ 2) := by
    simpa only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using
      ((isBigO_refl (fun t : ℝ => t ^ 2) (𝓝 0)).const_mul_left (‖X‖ ^ 2)).congr_left
        (fun t => mul_comm (‖X‖ ^ 2) (t ^ 2))
  exact h.trans hg

/-- The actual noncommutative short-product error is quadratic in the step size. -/
theorem trotter_local_isBigO (X Y : A) :
    (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) -
      NormedSpace.exp (t • (X + Y))) =O[𝓝 0] (fun t => t ^ 2) := by
  have hb (Z : A) : (fun t : ℝ => NormedSpace.exp (t • Z)) =O[𝓝 0]
      (fun _ => (1 : ℝ)) := by
    have hc : Continuous (fun t : ℝ => NormedSpace.exp (t • Z)) :=
      NormedSpace.exp_continuous.comp (by fun_prop)
    exact (hc.tendsto 0).isBigO_one ℝ
  have hl (Z : A) : (fun t : ℝ => 1 + t • Z) =O[𝓝 0]
      (fun _ => (1 : ℝ)) := by
    have hc : Continuous (fun t : ℝ => (1 : A) + t • Z) := by fun_prop
    exact (hc.tendsto 0).isBigO_one ℝ
  have hs (Z : A) : (fun t : ℝ => t • Z) =O[𝓝 0] (fun t => t) := by
    simpa using (isBigO_refl (fun t : ℝ => t) (𝓝 0)).smul
      ((tendsto_const_nhds (x := Z) (f := 𝓝 (0 : ℝ))).isBigO_one ℝ)
  have h1 := (exp_smul_remainder_isBigO X).mul (hb Y)
  have h2 := (hl X).mul (exp_smul_remainder_isBigO Y)
  have h3 := (hs X).mul (hs Y)
  simp only [mul_one, one_mul] at h1 h2
  simp only [← pow_two] at h3
  have h := ((h1.add h2).add h3).sub (exp_smul_remainder_isBigO (X + Y))
  convert h using 1
  ext t
  simp only [smul_add]
  simp only [sub_eq_add_neg, add_mul, mul_add, one_mul, mul_one, neg_mul, mul_neg]
  abel

/-- Short exponential products have a common sharp exponential growth bound. -/
theorem trotter_step_norm_bounds (X Y : A) (t : ℝ) :
    ‖NormedSpace.exp (t • X) * NormedSpace.exp (t • Y)‖ ≤
        Real.exp (|t| * (‖X‖ + ‖Y‖)) ∧
    ‖NormedSpace.exp (t • (X + Y))‖ ≤ Real.exp (|t| * (‖X‖ + ‖Y‖)) := by
  constructor
  · calc
      _ ≤ ‖NormedSpace.exp (t • X)‖ * ‖NormedSpace.exp (t • Y)‖ := norm_mul_le _ _
      _ ≤ Real.exp ‖t • X‖ * Real.exp ‖t • Y‖ := by gcongr <;> apply norm_exp_le
      _ = _ := by rw [← Real.exp_add]; simp [norm_smul, Real.norm_eq_abs, mul_add]
  · apply (norm_exp_le _).trans
    apply Real.exp_le_exp.mpr
    simp only [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)

/-- The n-step product error, before specializing the step to 1/n. -/
theorem trotter_iteration_bound (X Y : A) (t : ℝ) (m : ℕ) :
    ‖(NormedSpace.exp (t • X) * NormedSpace.exp (t • Y)) ^ m -
      (NormedSpace.exp (t • (X + Y))) ^ m‖ ≤
      (m : ℝ) * Real.exp ((m : ℝ) * (|t| * (‖X‖ + ‖Y‖))) *
        ‖NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) -
          NormedSpace.exp (t • (X + Y))‖ := by
  have hb := trotter_step_norm_bounds X Y t
  have hr : 1 ≤ Real.exp (|t| * (‖X‖ + ‖Y‖)) :=
    Real.one_le_exp (mul_nonneg (abs_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  convert norm_pow_sub_pow_bound _ _ _ hr hb.1 hb.2 m using 1
  rw [← Real.exp_nat_mul]

/-- At step size 1/(n+1), growth is bounded independently of the iteration count. -/
theorem trotter_reciprocal_bound (X Y : A) (n : ℕ) :
    ‖(NormedSpace.exp (((n + 1 : ℕ) : ℝ)⁻¹ • X) *
      NormedSpace.exp (((n + 1 : ℕ) : ℝ)⁻¹ • Y)) ^ (n + 1) - NormedSpace.exp (X + Y)‖ ≤
      ((n + 1 : ℕ) : ℝ) * Real.exp (‖X‖ + ‖Y‖) *
        ‖NormedSpace.exp (((n + 1 : ℕ) : ℝ)⁻¹ • X) *
          NormedSpace.exp (((n + 1 : ℕ) : ℝ)⁻¹ • Y) -
            NormedSpace.exp (((n + 1 : ℕ) : ℝ)⁻¹ • (X + Y))‖ := by
  have hn : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hn0 : 0 ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := by positivity
  have hp : (NormedSpace.exp (((n + 1 : ℕ) : ℝ)⁻¹ • (X + Y))) ^ (n + 1) =
      NormedSpace.exp (X + Y) := by
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_inv_cancel₀ hn, one_smul]
  have h := trotter_iteration_bound X Y (((n + 1 : ℕ) : ℝ)⁻¹) (n + 1)
  simpa only [hp, abs_of_nonneg hn0, ← mul_assoc, mul_inv_cancel₀ hn, one_mul] using h

/-- The noncommutative Lie--Trotter product formula in a real Banach algebra. -/
theorem tendsto_trotter (X Y : A) :
    Filter.Tendsto (fun n : ℕ =>
      (NormedSpace.exp (((n + 1 : ℕ) : ℝ)⁻¹ • X) *
       NormedSpace.exp (((n + 1 : ℕ) : ℝ)⁻¹ • Y)) ^ (n + 1))
      Filter.atTop (𝓝 (NormedSpace.exp (X + Y))) := by
  have ht : Filter.Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹)
      Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  obtain ⟨C, hC⟩ := ((trotter_local_isBigO X Y).comp_tendsto ht).bound
  have hlim : Filter.Tendsto (fun n : ℕ =>
      C * Real.exp (‖X‖ + ‖Y‖) * (((n + 1 : ℕ) : ℝ))⁻¹)
      Filter.atTop (𝓝 0) := by
    simpa using ht.const_mul (C * Real.exp (‖X‖ + ‖Y‖))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [hC] with n hn
  have hnz : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hnn : 0 ≤ (((n + 1 : ℕ) : ℝ)) := by positivity
  calc
    _ ≤ ((n + 1 : ℕ) : ℝ) * Real.exp (‖X‖ + ‖Y‖) *
        ‖NormedSpace.exp (((n + 1 : ℕ) : ℝ)⁻¹ • X) *
          NormedSpace.exp (((n + 1 : ℕ) : ℝ)⁻¹ • Y) -
            NormedSpace.exp (((n + 1 : ℕ) : ℝ)⁻¹ • (X + Y))‖ :=
      trotter_reciprocal_bound X Y n
    _ ≤ ((n + 1 : ℕ) : ℝ) * Real.exp (‖X‖ + ‖Y‖) *
        (C * ((((n + 1 : ℕ) : ℝ))⁻¹ ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hnn (Real.exp_pos _).le)
      simpa only [Function.comp_apply, Real.norm_eq_abs, abs_pow, sq_abs] using hn
    _ = _ := by field_simp

/-- Trotter and actual ambient closedness give unrestricted addition of generators. -/
theorem add_generator {H : Submonoid A} (hH : IsClosed (H : Set A))
    {X Y : A} (hX : IsGenerator H X) (hY : IsGenerator H Y) : IsGenerator H (X + Y) := by
  intro t
  have h := tendsto_trotter (t • X) (t • Y)
  rw [← smul_add] at h
  apply hH.mem_of_tendsto h
  apply Filter.Eventually.of_forall
  intro n
  apply H.pow_mem
  apply H.mul_mem
  · simpa [smul_smul] using hX ((((n + 1 : ℕ) : ℝ))⁻¹ * t)
  · simpa [smul_smul] using hY ((((n + 1 : ℕ) : ℝ))⁻¹ * t)

/-- Actual exponential generators form a real submodule, by the proved Trotter formula. -/
def generatorSubmodule (H : Submonoid A) (hH : IsClosed (H : Set A)) : Submodule ℝ A where
  carrier := {X | IsGenerator H X}
  zero_mem' := zero_generator H
  add_mem' := add_generator hH
  smul_mem' := fun c _ h => smul_generator h c

/-- Exponential conjugation preserves actual generators. -/
theorem conjugate_generator {H : Submonoid A} {X Y : A}
    (hX : IsGenerator H X) (hY : IsGenerator H Y) (s : ℝ) :
    IsGenerator H (NormedSpace.exp (s • X) * Y * NormedSpace.exp (-(s • X))) := by
  let u : Aˣ := ⟨NormedSpace.exp (s • X), NormedSpace.exp (-(s • X)), by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl (s • X)).neg_right]
    simp, by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl (s • X)).neg_left]
    simp⟩
  intro t
  have heq : t • (NormedSpace.exp (s • X) * Y * NormedSpace.exp (-(s • X))) =
      (u : A) * (t • Y) * ↑u⁻¹ := by
    simp only [u, Units.val_mk, Units.inv_mk, smul_mul_assoc, mul_smul_comm]
  rw [heq, NormedSpace.exp_units_conj]
  exact H.mul_mem (H.mul_mem (hX s) (hY t)) (by simpa [u, neg_smul] using hX (-s))

/-- Bracket closure follows from a genuine conjugation derivative and closedness. -/
theorem commutator_generator {H : Submonoid A} (hH : IsClosed (H : Set A))
    {X Y : A} (hX : IsGenerator H X) (hY : IsGenerator H Y) :
    IsGenerator H (X * Y - Y * X) := by
  let f : ℝ → A := fun s => NormedSpace.exp (s • X) * Y * NormedSpace.exp (s • (-X))
  have hdX : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
  have hdnX : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (-X))) (-X) 0 := by
    simpa using hasDerivAt_exp_smul_const (-X) (0 : ℝ)
  have hd : HasDerivAt f (X * Y - Y * X) 0 := by
    simpa [f, sub_eq_add_neg, Pi.mul_def] using (hdX.mul_const Y).mul hdnX
  apply (isClosed_generators H hH).mem_of_tendsto hd.tendsto_slope
  apply Filter.Eventually.of_forall
  intro s
  change IsGenerator H (slope f 0 s)
  rw [slope_def_module]
  apply smul_generator
  have hf0 : f 0 = Y := by simp [f]
  rw [hf0, sub_eq_add_neg]
  apply add_generator hH _ (neg_generator hY)
  simpa [f, smul_neg] using conjugate_generator hX hY s

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie algebra of actual exponential generators for an ambient-closed monoid. -/
def generatorLieSubalgebra (H : Submonoid A) (hH : IsClosed (H : Set A)) :
    LieSubalgebra ℝ A :=
  { generatorSubmodule H hH with
    lie_mem' := fun hX hY => commutator_generator hH hX hY }

/-- Underlying matrices of a subgroup of units, without claiming ambient closedness. -/
def unitImage (H : Subgroup Aˣ) : Submonoid A := H.toSubmonoid.map (Units.coeHom A)

/-- Relative closedness in the unit group suffices at an invertible limit. -/
theorem unit_mem_closure_image_iff (H : Subgroup Aˣ) (hH : IsClosed (H : Set Aˣ))
    (u : Aˣ) : (u : A) ∈ closure (unitImage H : Set A) ↔ u ∈ H := by
  have heq := Units.isOpenEmbedding_val.toIsEmbedding.closure_eq_preimage_closure_image
    (H : Set Aˣ)
  rw [hH.closure_eq] at heq
  change (u : A) ∈ closure ((fun u : Aˣ => (u : A)) '' (H : Set Aˣ)) ↔ u ∈ H
  exact (Set.ext_iff.mp heq u).symm

/-- Exponential membership in the ambient closure is already membership in the
original relatively closed subgroup, because exponentials are invertible. -/
theorem generator_closure_unitImage_iff (H : Subgroup Aˣ) (hH : IsClosed (H : Set Aˣ))
    (X : A) : IsGenerator (unitImage H).topologicalClosure X ↔ IsGenerator (unitImage H) X := by
  constructor
  · intro h t
    obtain ⟨u, hu⟩ := NormedSpace.isUnit_exp (t • X)
    have ht : NormedSpace.exp (t • X) ∈ closure (unitImage H : Set A) := h t
    have hm : (u : A) ∈ closure (unitImage H : Set A) := by rw [hu]; exact ht
    have hmu := (unit_mem_closure_image_iff H hH u).mp hm
    exact ⟨u, hmu, hu⟩
  · intro h t
    exact Submonoid.le_topologicalClosure _ (h t)

/-- A relatively closed subgroup of GL has a real Lie algebra of actual
one-parameter exponential generators. No Lie-integrability hypothesis occurs. -/
def closedUnitsLieSubalgebra (H : Subgroup Aˣ) (hH : IsClosed (H : Set Aˣ)) :
    LieSubalgebra ℝ A := generatorLieSubalgebra (unitImage H).topologicalClosure isClosed_closure

/-- The carrier is exactly exponential membership in the original subgroup image. -/
theorem mem_closedUnitsLieSubalgebra_iff (H : Subgroup Aˣ) (hH : IsClosed (H : Set Aˣ)) (X : A) :
    X ∈ closedUnitsLieSubalgebra H hH ↔ IsGenerator (unitImage H) X :=
  generator_closure_unitImage_iff H hH X

section Matrices
open scoped Matrix.Norms.L2Operator
variable {n 𝕂 : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [RCLike 𝕂]

noncomputable local instance : NormedAlgebra ℝ (Matrix n n 𝕂) where
  norm_smul_le := by
    intro r M
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕂)]
    simpa using (norm_smul_le (r : 𝕂) M)

/-- Matrix specialization using the submultiplicative L² operator norm.
For complex matrices this is a real Lie algebra, as required by real time parameters. -/
noncomputable def closedMatrixLieSubalgebra (H : Subgroup (Matrix n n 𝕂)ˣ)
    (hH : IsClosed (H : Set (Matrix n n 𝕂)ˣ)) : LieSubalgebra ℝ (Matrix n n 𝕂) :=
  closedUnitsLieSubalgebra H hH

/-- No ambient-matrix closedness is assumed in the GL matrix specialization. -/
theorem mem_closedMatrixLieSubalgebra_iff (H : Subgroup (Matrix n n 𝕂)ˣ)
    (hH : IsClosed (H : Set (Matrix n n 𝕂)ˣ)) (X : Matrix n n 𝕂) :
    X ∈ closedMatrixLieSubalgebra H hH ↔
      ∀ t : ℝ, ∃ u ∈ H, (u : Matrix n n 𝕂) = NormedSpace.exp (t • X) :=
  mem_closedUnitsLieSubalgebra_iff H hH X
end Matrices

end AmplitudeNorm.ClosedSubgroupLie
