import AmplitudeNorm.SpecialLinearResidual
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.Fin.Basic

namespace AmplitudeNorm.DeterminantNormalization
open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

noncomputable def factor (M : Matrix ι ι ℂ) : ℂ :=
  (M.det ^ ((Fintype.card ι : ℂ)⁻¹))⁻¹

noncomputable def normalize (M : Matrix ι ι ℂ) : Matrix ι ι ℂ := factor M • M

@[simp] theorem factor_one : factor (1 : Matrix ι ι ℂ) = 1 := by simp [factor]
@[simp] theorem normalize_one : normalize (1 : Matrix ι ι ℂ) = 1 := by simp [normalize]

theorem factor_ne_zero {M : Matrix ι ι ℂ} (hM : M.det ≠ 0) : factor M ≠ 0 := by
  apply inv_ne_zero
  intro hz
  have hp := Complex.cpow_nat_inv_pow M.det (Fintype.card_ne_zero (α := ι))
  rw [hz,zero_pow (Fintype.card_ne_zero)] at hp
  exact hM hp.symm

theorem normalize_det {M : Matrix ι ι ℂ} (hM : M.det ≠ 0) : (normalize M).det = 1 := by
  rw [normalize,Matrix.det_smul,factor,inv_pow,
    Complex.cpow_nat_inv_pow M.det (Fintype.card_ne_zero), inv_mul_cancel₀ hM]

theorem factor_continuousAt_one : ContinuousAt (factor : Matrix ι ι ℂ → ℂ) 1 := by
  have hd : ContinuousAt (Matrix.det : Matrix ι ι ℂ → ℂ) 1 := by fun_prop
  have hp : ContinuousAt (fun M : Matrix ι ι ℂ => M.det ^ ((Fintype.card ι : ℂ)⁻¹)) 1 := by
    apply ContinuousAt.cpow hd continuousAt_const
    simp
  exact hp.inv₀ (by simp)

theorem normalize_continuousAt_one : ContinuousAt (normalize : Matrix ι ι ℂ → Matrix ι ι ℂ) 1 :=
  factor_continuousAt_one.smul continuousAt_id

/-- Scalar saturation removes the determinant-one restriction. The inverse
still comes from the same closed forward semigroup. -/
theorem inverse_near_one [Nontrivial ι] [AddGroup ι] (a : ι)
    (hthird : ∀ i j : ι, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k)
    (S : Submonoid (Matrix ι ι ℂ)) (hS : IsClosed (S : Set (Matrix ι ι ℂ)))
    (hsmul : ∀ z : ℂ, z ≠ 0 → ∀ M ∈ S, z • M ∈ S)
    (hSL : ∀ g : SpecialLinearGroup ι ℝ,
      (RealComplexControlIntegration.realSLtoComplexGL g : Matrix ι ι ℂ) ∈ S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : (Matrix ι ι ℂ)ˣ, (w : Matrix ι ι ℂ) ∈ S →
      ‖(w : Matrix ι ι ℂ)-1‖ < ε → (↑w⁻¹ : Matrix ι ι ℂ) ∈ S := by
  obtain ⟨δ,hδ,hlocal⟩ := SpecialLinearResidual.inverse_near_one_of_realSL a hthird S hS hSL
  have hn := normalize_continuousAt_one (ι := ι)
  rw [ContinuousAt,normalize_one] at hn
  have hev := Metric.tendsto_nhds.1 hn δ hδ
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε,hε,?_⟩
  intro w hw hnear
  have hdet : (w : Matrix ι ι ℂ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 w.isUnit).ne_zero
  have hz := factor_ne_zero hdet
  have hnS : normalize (w : Matrix ι ι ℂ) ∈ S := hsmul _ hz _ hw
  have hunit : IsUnit (normalize (w : Matrix ι ι ℂ)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).2
    rw [normalize_det hdet]
    exact isUnit_one
  obtain ⟨v,hv⟩ := hunit
  have hvS : (v : Matrix ι ι ℂ) ∈ S := hv.symm ▸ hnS
  have hvinv := hlocal v hvS (by rw [hv,normalize_det hdet])
    (by rw [hv]; simpa only [dist_eq_norm] using hball (by simpa only [dist_eq_norm] using hnear))
  have hrecovery : factor (w : Matrix ι ι ℂ) • (↑v⁻¹ : Matrix ι ι ℂ) =
      (↑w⁻¹ : Matrix ι ι ℂ) := by
    have hvid : (v : Matrix ι ι ℂ) * (↑v⁻¹ : Matrix ι ι ℂ) = 1 := by simp
    have he := congrArg (fun N : Matrix ι ι ℂ => (↑w⁻¹ : Matrix ι ι ℂ) * N) hvid
    rw [← mul_assoc,hv,normalize,Matrix.mul_smul] at he
    simpa using he
  rw [← hrecovery]
  exact hsmul _ hz _ hvinv

/-- No additive structure on the sector index is required in the public result:
it is supplied internally by any finite enumeration. -/
theorem inverse_near_one_of_card [Nontrivial ι] (hcard : 3 ≤ Fintype.card ι)
    (S : Submonoid (Matrix ι ι ℂ)) (hS : IsClosed (S : Set (Matrix ι ι ℂ)))
    (hsmul : ∀ z : ℂ, z ≠ 0 → ∀ M ∈ S, z • M ∈ S)
    (hSL : ∀ g : SpecialLinearGroup ι ℝ,
      (RealComplexControlIntegration.realSLtoComplexGL g : Matrix ι ι ℂ) ∈ S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : (Matrix ι ι ℂ)ˣ, (w : Matrix ι ι ℂ) ∈ S →
      ‖(w : Matrix ι ι ℂ)-1‖ < ε → (↑w⁻¹ : Matrix ι ι ℂ) ∈ S := by
  letI : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  letI : AddCommGroup ι := (Fintype.equivFin ι).addCommGroup
  have hthird : ∀ i j : ι, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by
    intro i j hij
    have hlt : ({i,j} : Finset ι).card < (Finset.univ : Finset ι).card := by
      simp only [Finset.card_pair hij,Finset.card_univ]
      omega
    obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    exact ⟨k,Ne.symm hk.1,Ne.symm hk.2⟩
  exact inverse_near_one (Classical.choice (inferInstance : Nonempty ι)) hthird S hS hsmul hSL

end AmplitudeNorm.DeterminantNormalization
