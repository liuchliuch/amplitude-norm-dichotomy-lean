import AmplitudeNorm.ClosedSubgroupLie
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Actual positive-word inverse approximation from a locally contracting residual.
The inverse is used only to identify the limit, never as a constructed letter. -/
namespace AmplitudeNorm.PositiveWordInversion
open Filter Topology
variable {A : Type*} [NormedRing A] [NormOneClass A]

/-- Residual and accumulated correction are both forward products. -/
def residual (T : A → A) (M : A) : ℕ → A
  | 0 => M
  | n+1 => T (residual T M n) * residual T M n

def correction (T : A → A) (M : A) : ℕ → A
  | 0 => 1
  | n+1 => T (residual T M n) * correction T M n

theorem residual_eq_correction_mul (T : A → A) (M : A) (n : ℕ) :
    residual T M n = correction T M n * M := by
  induction n with
  | zero => simp [residual,correction]
  | succ n ih => rw [residual,correction,ih,← mul_assoc]

theorem residual_mem (S : Submonoid A) (T : A → A) (hT : ∀ x ∈ S, T x ∈ S)
    {M : A} (hM : M ∈ S) (n : ℕ) : residual T M n ∈ S := by
  induction n with
  | zero => exact hM
  | succ n ih => exact S.mul_mem (hT _ ih) ih

theorem correction_mem (S : Submonoid A) (T : A → A) (hT : ∀ x ∈ S, T x ∈ S)
    {M : A} (hM : M ∈ S) (n : ℕ) : correction T M n ∈ S := by
  induction n with
  | zero => exact S.one_mem
  | succ n ih => exact S.mul_mem (hT _ (residual_mem S T hT hM n)) ih

theorem residual_predicate (P : A → Prop) (T : A → A)
    (hT : ∀ x, P x → P (T x*x)) {M : A} (hM : P M) (n : ℕ) : P (residual T M n) := by
  induction n with
  | zero => exact hM
  | succ n ih => exact hT _ ih

/-- A first-order vanishing residual suffices: a fixed one-half contraction
keeps every iterate in the chosen neighborhood and drives it geometrically to I. -/
theorem residual_bound (P : A → Prop) (T : A → A) (δ : ℝ)
    (hP : ∀ x, P x → P (T x*x))
    (hcon : ∀ x, P x → ‖x-1‖ < δ → ‖T x*x-1‖ ≤ (1/2 : ℝ)*‖x-1‖)
    {M : A} (hM : P M) (hnear : ‖M-1‖ < δ) (n : ℕ) :
    ‖residual T M n-1‖ ≤ (1/2 : ℝ)^n*‖M-1‖ := by
  induction n with
  | zero => simp [residual]
  | succ n ih =>
    have hpow : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hn : ‖residual T M n-1‖ < δ := lt_of_le_of_lt
      (ih.trans (by nlinarith [norm_nonneg (M-1)])) hnear
    calc
      _ ≤ (1/2 : ℝ)*‖residual T M n-1‖ := hcon _ (residual_predicate P T hP hM n) hn
      _ ≤ (1/2 : ℝ)*((1/2 : ℝ)^n*‖M-1‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

theorem residual_tendsto (P : A → Prop) (T : A → A) (δ : ℝ)
    (hP : ∀ x, P x → P (T x*x))
    (hcon : ∀ x, P x → ‖x-1‖ < δ → ‖T x*x-1‖ ≤ (1/2 : ℝ)*‖x-1‖)
    {M : A} (hM : P M) (hnear : ‖M-1‖ < δ) : Tendsto (residual T M) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hp : Tendsto (fun n : ℕ => (1/2 : ℝ)^n*‖M-1‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ)<1)).mul_const ‖M-1‖
  exact squeeze_zero (fun n => norm_nonneg _) (residual_bound P T δ hP hcon hM hnear) hp

/-- A closed semigroup acquires this inverse as a limit of actual positive words.
The predicate can be det=1; no inverse-closure assumption is used. -/
theorem inverse_mem_of_residual_contraction (S : Submonoid A) (hS : IsClosed (S : Set A))
    (P : A → Prop) (T : A → A) (δ : ℝ)
    (hT : ∀ x ∈ S, T x ∈ S) (hP : ∀ x, P x → P (T x*x))
    (hcon : ∀ x, P x → ‖x-1‖ < δ → ‖T x*x-1‖ ≤ (1/2 : ℝ)*‖x-1‖)
    (u : Aˣ) (hu : (u : A) ∈ S) (huP : P u) (hnear : ‖(u : A)-1‖ < δ) :
    ((u⁻¹ : Aˣ) : A) ∈ S := by
  have hr := residual_tendsto P T δ hP hcon huP hnear
  have he (n : ℕ) : correction T (u : A) n = residual T (u : A) n * (↑u⁻¹ : A) := by
    rw [residual_eq_correction_mul,mul_assoc]
    simp
  have hb : Tendsto (correction T (u : A)) atTop (𝓝 (↑u⁻¹ : A)) := by
    have hfun : correction T (u : A) = fun n => residual T (u : A) n * (↑u⁻¹ : A) := funext he
    rw [hfun]
    simpa only [one_mul] using hr.mul_const (↑u⁻¹ : A)
  exact hS.mem_of_tendsto hb (Filter.Eventually.of_forall (correction_mem S T hT hu))

section Differentiable
variable [NormedAlgebra ℝ A]

/-- Vanishing first derivative gives a uniform contraction on any exact constraint
on which the correction term vanishes. -/
theorem contraction_of_derivative_zero (T F : A → A) (P : A → Prop)
    (hF : HasFDerivAt F (0 : A →L[ℝ] A) 1) (hFone : F 1 = 0)
    (hconstraint : ∀ x, P x → F x = T x*x-1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, P x → ‖x-1‖ < δ →
      ‖T x*x-1‖ ≤ (1/2 : ℝ)*‖x-1‖ := by
  have he := Asymptotics.isLittleO_iff.1 hF.isLittleO (by norm_num : (0:ℝ)<1/2)
  simp only [hFone, sub_zero, ContinuousLinearMap.zero_apply] at he
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 he
  refine ⟨δ, hδ, ?_⟩
  intro x hx hnear
  rw [← hconstraint x hx]
  exact hball (by simpa only [dist_eq_norm] using hnear)

/-- Products of maps fixing I have the sum of their linearizations at I.
No commutativity of the ambient algebra is used. -/
theorem product_derivative_at_one {ι : Type*} (l : List ι)
    (f : ι → A → A) (df : ι → A →L[ℝ] A)
    (hf : ∀ i, HasFDerivAt (f i) (df i) 1) (hfix : ∀ i, f i 1 = 1) :
    HasFDerivAt (fun x => (l.map (fun i => f i x)).prod)
      (l.map df).sum 1 := by
  induction l with
  | nil => simpa using (hasFDerivAt_const (1 : A) (1 : A))
  | cons i l ih =>
    have hprod : (l.map (fun j => f j 1)).prod = 1 := by
      simp [hfix]
    convert (hf i).mul' ih using 1
    · rfl
    · ext x
      simp [hfix, hprod, add_comm]

/-- Equality of the linearized residual and a constraint function produces a
neighborhood on which every constrained positive word has its inverse in S. -/
theorem local_inverse_of_matching_derivatives
    (S : Submonoid A) (hS : IsClosed (S : Set A))
    (P : A → Prop) (T D : A → A) (L : A →L[ℝ] A)
    (hT : ∀ x ∈ S, T x ∈ S) (hP : ∀ x, P x → P (T x*x))
    (hR : HasFDerivAt (fun x => T x*x) L 1)
    (hD : HasFDerivAt D L 1) (hTone : T 1 = 1) (hDone : D 1 = 1)
    (hconstraint : ∀ x, P x → D x = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Aˣ, (u : A) ∈ S → P u →
      ‖(u : A)-1‖ < δ → ((u⁻¹ : Aˣ) : A) ∈ S := by
  have hzero : HasFDerivAt (fun x => T x*x-D x) (0 : A →L[ℝ] A) 1 := by
    convert hR.sub hD using 1 <;> simp
  obtain ⟨δ,hδ,hcon⟩ := contraction_of_derivative_zero T (fun x => T x*x-D x) P
    hzero (by simp [hTone,hDone]) (by intro x hx; rw [hconstraint x hx])
  exact ⟨δ,hδ,fun u hu hp hn =>
    inverse_mem_of_residual_contraction S hS P T δ hT hP hcon u hu hp hn⟩

end Differentiable
end AmplitudeNorm.PositiveWordInversion
