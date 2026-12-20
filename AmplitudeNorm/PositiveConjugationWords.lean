import AmplitudeNorm.PositiveWordInversion
import Mathlib.Analysis.Normed.Operator.Mul

namespace AmplitudeNorm.PositiveConjugationWords
open PositiveWordInversion
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

noncomputable def conjugateLinear (u : Aˣ) : A →L[ℝ] A :=
  ContinuousLinearMap.mulLeftRight ℝ A (u : A) (↑u⁻¹ : A)

@[simp] theorem conjugateLinear_apply (u : Aˣ) (x : A) :
    conjugateLinear u x = (u : A)*x*(↑u⁻¹ : A) := rfl

@[simp] theorem conjugateLinear_one (u : Aˣ) : conjugateLinear u 1 = 1 := by
  simp [conjugateLinear_apply]

noncomputable def correctionWord (u : κ → Aˣ) (e : κ) (x : A) : A :=
  (((Finset.univ.erase e).toList).map (fun i => conjugateLinear (u i) x)).prod

theorem correctionWord_mem (S : Submonoid A) (u : κ → Aˣ) (e : κ)
    (hu : ∀ i, (u i : A) ∈ S) (hinv : ∀ i, (↑((u i)⁻¹) : A) ∈ S)
    {x : A} (hx : x ∈ S) : correctionWord u e x ∈ S := by
  apply Submonoid.list_prod_mem
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hy
  exact S.mul_mem (S.mul_mem (hu i) hx) (hinv i)

@[simp] theorem correctionWord_one (u : κ → Aˣ) (e : κ) : correctionWord u e 1 = 1 := by
  simp [correctionWord]

theorem residual_derivative (u : κ → Aˣ) (e : κ) (he : u e = 1) :
    HasFDerivAt (fun x => correctionWord u e x*x)
      (∑ i, conjugateLinear (u i)) 1 := by
  let l := (Finset.univ.erase e).toList ++ [e]
  have hd := product_derivative_at_one l (fun i => conjugateLinear (u i))
    (fun i => conjugateLinear (u i)) (fun i => (conjugateLinear (u i)).hasFDerivAt)
    (fun i => conjugateLinear_one (u i))
  have hfun : (fun x => (l.map (fun i => conjugateLinear (u i) x)).prod) =
      (fun x => correctionWord u e x*x) := by
    funext x
    simp [l,correctionWord,he]
  have hsum : (l.map (fun i => conjugateLinear (u i))).sum = ∑ i, conjugateLinear (u i) := by
    simp only [l,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    rw [Finset.sum_map_toList]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ e)
  rw [hfun,hsum] at hd
  exact hd

end AmplitudeNorm.PositiveConjugationWords
