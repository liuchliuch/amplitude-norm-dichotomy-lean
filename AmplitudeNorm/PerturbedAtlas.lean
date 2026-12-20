import AmplitudeNorm.ContractingWords
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-!
# A robust affine contracting atlas

The covering property is proved by Banach's fixed-point theorem, not assumed.
The remaining density step must prove that selected physical projective maps
have the uniform perturbation bounds used here. No physical inverse is executed.
-/
namespace AmplitudeNorm.PerturbedAtlas
open scoped NNReal


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def affine (a : E) (h : E → E) (x : E) : E := a + (1 / 4 : ℝ) • x + h x

omit [CompleteSpace E] in
theorem forward_bound (a : E) (h : E → E) (R : ℝ) (hR : 0 ≤ R)
    (ha : ‖a‖ ≤ R) (hh : ∀ x, ‖x‖ ≤ 3 * R → ‖h x‖ ≤ R / 16)
    {x : E} (hx : ‖x‖ ≤ 3 * R) : ‖affine a h x‖ ≤ 3 * R := by
  have hs : ‖(1 / 4 : ℝ) • x‖ = (1 / 4 : ℝ) * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]; norm_num
  have h₁ := norm_add_le a ((1 / 4 : ℝ) • x)
  have h₂ := norm_add_le (a + (1 / 4 : ℝ) • x) (h x)
  dsimp [affine]
  rw [hs] at h₁
  linarith [hh x hx]

omit [CompleteSpace E] in
theorem forward_contracts (a : E) (h : E → E) (R : ℝ)
    (hlip : ∀ x, ‖x‖ ≤ 3 * R → ∀ y, ‖y‖ ≤ 3 * R →
      ‖h x - h y‖ ≤ (1 / 12 : ℝ) * ‖x - y‖)
    {x y : E} (hx : ‖x‖ ≤ 3 * R) (hy : ‖y‖ ≤ 3 * R) :
    ‖affine a h x - affine a h y‖ ≤ (1 / 3 : ℝ) * ‖x - y‖ := by
  have heq : affine a h x - affine a h y =
      (1 / 4 : ℝ) • (x - y) + (h x - h y) := by simp [affine, smul_sub]; abel
  rw [heq]
  have hn := norm_add_le ((1 / 4 : ℝ) • (x - y)) (h x - h y)
  have hs : ‖(1 / 4 : ℝ) • (x - y)‖ = (1 / 4 : ℝ) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]; norm_num
  rw [hs] at hn
  linarith [hlip x hx y hy]

/-- Every point within R/8 of the center has a preimage of norm at most 3R/4.
The inverse is proved to exist mathematically; it is not a physical gate. -/
theorem local_preimage (a : E) (h : E → E) (R : ℝ) (hR : 0 ≤ R)
    (hh : ∀ x, ‖x‖ ≤ 3 * R → ‖h x‖ ≤ R / 16)
    (hlip : ∀ x, ‖x‖ ≤ 3 * R → ∀ y, ‖y‖ ≤ 3 * R →
      ‖h x - h y‖ ≤ (1 / 12 : ℝ) * ‖x - y‖)
    {z : E} (hz : ‖z - a‖ ≤ R / 8) :
    ∃ y : E, ‖y‖ ≤ 3 * R / 4 ∧ affine a h y = z := by
  let S := Metric.closedBall (0 : E) (3 * R / 4)
  let F : E → E := fun y => (4 : ℝ) • (z - a - h y)
  have memS {y : E} (hy : y ∈ S) : ‖y‖ ≤ 3 * R / 4 := by
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using hy
  have hmaps : Set.MapsTo F S S := by
    intro y hy
    have hy' : ‖y‖ ≤ 3 * R := by linarith [memS hy]
    have hn := norm_sub_le (z - a) (h y)
    have hs : ‖F y‖ = 4 * ‖z - a - h y‖ := by
      norm_num [F, norm_smul]
    have hb : ‖F y‖ ≤ 3 * R / 4 := by linarith [hh y hy']
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using hb
  have hcontract : ContractingWith (1 / 3 : ℝ≥0) (hmaps.restrict F S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    have hx : ‖(x : E)‖ ≤ 3 * R := by linarith [memS x.property]
    have hy : ‖(y : E)‖ ≤ 3 * R := by linarith [memS y.property]
    change dist (F x) (F y) ≤ ((1 / 3 : ℝ≥0) : ℝ) * dist (x : E) (y : E)
    have heq : F x - F y = (-4 : ℝ) • (h x - h y) := by dsimp [F]; module
    rw [dist_eq_norm, dist_eq_norm, heq, norm_smul]
    norm_num
    nlinarith [hlip x hx y hy]
  have h0 : (0 : E) ∈ S := by simp [S]; positivity
  obtain ⟨y, hy, hf, _, _⟩ := hcontract.exists_fixedPoint'
    (Metric.isClosed_closedBall.isComplete) hmaps h0 (edist_ne_top _ _)
  refine ⟨y, memS hy, ?_⟩
  have heq : (1 / 4 : ℝ) • y = z - a - h y := by
    have he := congrArg (fun v : E => (1 / 4 : ℝ) • v) hf.eq
    simpa [F, smul_smul] using he.symm
  rw [affine, heq]
  abel

/-- The finite-net condition plus perturbation bounds supplies the cover,
forward invariance, and contraction required by the positive-word compiler. -/
theorem atlas {ι : Type*} (a : ι → E) (h : ι → E → E) (R : ℝ) (hR : 0 ≤ R)
    (ha : ∀ i, ‖a i‖ ≤ R)
    (hnet : ∀ z, ‖z‖ ≤ R → ∃ i, ‖z - a i‖ ≤ R / 8)
    (hh : ∀ i x, ‖x‖ ≤ 3 * R → ‖h i x‖ ≤ R / 16)
    (hlip : ∀ i x, ‖x‖ ≤ 3 * R → ∀ y, ‖y‖ ≤ 3 * R →
      ‖h i x - h i y‖ ≤ (1 / 12 : ℝ) * ‖x - y‖) :
    (∀ i x, ‖x‖ ≤ 3 * R → ‖affine (a i) (h i) x‖ ≤ 3 * R) ∧
    (∀ i x, ‖x‖ ≤ 3 * R → ∀ y, ‖y‖ ≤ 3 * R →
      ‖affine (a i) (h i) x - affine (a i) (h i) y‖ ≤ (1 / 3 : ℝ) * ‖x - y‖) ∧
    (∀ z, ‖z‖ ≤ R → ∃ i y, ‖y‖ ≤ R ∧ affine (a i) (h i) y = z) := by
  refine ⟨fun i x hx => forward_bound (a i) (h i) R hR (ha i) (hh i) hx,
    fun i x hx y hy => forward_contracts (a i) (h i) R (hlip i) hx hy, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := hnet z hz
  obtain ⟨y, hy, he⟩ := local_preimage (a i) (h i) R hR (hh i) (hlip i) hi
  exact ⟨i, y, by linarith, he⟩

end AmplitudeNorm.PerturbedAtlas
