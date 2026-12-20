import AmplitudeNorm.CompactUnaryBoundaryGrid

/-! The symbolic factor-minor polynomial is the affine chart of the homogeneous
physical-boundary determinant. This is an identity of coefficient tensors. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open MvPolynomial StateTensorPolynomial ProductTensorPolynomials TensorFactorMinor BinaryCoefficients
variable {τ K : Type*} [Fintype τ] [DecidableEq τ] [Field K]

def retainedBits (a b : Bool) : Bool → Bool := fun c => if c then b else a

def tensorSlices (v : (Bool ⊕ τ → Bool) → K) : Bool → Bool → (τ → Bool) → K :=
  fun a b z => v (Sum.elim (retainedBits a b) z)

theorem eval_specialize_retained (P : MvPolynomial (Bool ⊕ τ) K)
    (t : τ → K) (r : Bool → K) :
    eval r (MvPolynomial.map (eval t) (retainedPolynomial P)) = eval (Sum.elim r t) P := by
  let φ := (eval r).comp ((MvPolynomial.map (eval t)).comp
    (sumAlgEquiv K Bool τ).toRingEquiv.toRingHom)
  have he : φ = eval (Sum.elim r t) := by
    ext k
    · simp [φ]
    · cases k <;> simp [φ]
  exact DFunLike.congr_fun he P

theorem specialize_retained_tensor [Infinite K] (v : (Bool ⊕ τ → Bool) → K) (t : τ → K) :
    MvPolynomial.map (eval t) (retainedPolynomial (tensorPolynomial v)) =
      tensorPolynomial (fun b : Bool → Bool =>
        ∑ z : τ → Bool, v (Sum.elim b z) * ∏ i, if z i then t i else 1) := by
  have he : (MvPolynomial.map (eval t)).comp
      (sumAlgEquiv K Bool τ).toRingEquiv.toRingHom = ChoiInputSpecialization.inputSpecialization t := by
    ext k
    · simp [ChoiInputSpecialization.inputSpecialization]
    · cases k <;> simp [ChoiInputSpecialization.inputSpecialization]
  have hm := DFunLike.congr_fun he (tensorPolynomial v)
  change MvPolynomial.map (eval t) (retainedPolynomial (tensorPolynomial v)) = _ at hm
  rw [hm]
  let U : Matrix (Bool → Bool) (τ → Bool) K := fun b s => v (Sum.elim b s)
  have hv : ChoiInputSpecialization.choiTensor U = v := by
    funext s
    change v (Sum.elim (s ∘ Sum.inl) (s ∘ Sum.inr)) = v s
    congr 1
    funext i
    cases i <;> rfl
  rw [← hv, ChoiInputSpecialization.specialize_choi_tensor]
  rfl

theorem polynomialDet_tensor (f : (Bool → Bool) → K) :
    polynomialDet (tensorPolynomial f) =
      f (retainedBits false false) * f (retainedBits true true) -
      f (retainedBits true false) * f (retainedBits false true) := by
  have hex (a b : Bool) : MultiaffineFactors.booleanExponent (retainedBits a b) =
      (if a then Finsupp.single false 1 else 0) + (if b then Finsupp.single true 1 else 0) := by
    ext k
    cases a <;> cases b <;> cases k <;>
      simp [MultiaffineFactors.booleanExponent, retainedBits]
  have ha : a (tensorPolynomial f) = f (retainedBits false false) := by
    simpa only [hex, Bool.false_eq_true, ite_false, add_zero, a] using
      coeff_tensorPolynomial f (retainedBits false false)
  have hb : b (tensorPolynomial f) = f (retainedBits true false) := by
    simpa only [hex, Bool.false_eq_true, ite_false, ite_true, add_zero, b] using
      coeff_tensorPolynomial f (retainedBits true false)
  have hc : c (tensorPolynomial f) = f (retainedBits false true) := by
    simpa only [hex, Bool.false_eq_true, ite_false, ite_true, zero_add, c] using
      coeff_tensorPolynomial f (retainedBits false true)
  have hd : d (tensorPolynomial f) = f (retainedBits true true) := by
    simpa only [hex, ite_true, d] using coeff_tensorPolynomial f (retainedBits true true)
  rw [polynomialDet, ha, hb, hc, hd]

/-- Exact affine-chart equality, used only to certify nonzero homogeneous
determinant; the final finite-grid theorem still permits zero first coordinates. -/
theorem eval_symbolicDet_tensor [Infinite K] (v : (Bool ⊕ τ → Bool) → K) (t : τ → K) :
    eval t (symbolicDet (tensorPolynomial v)) =
      contractDet (tensorSlices v) (fun i => (1, t i)) := by
  rw [symbolicDet, ← polynomialDet_map, specialize_retained_tensor, polynomialDet_tensor]
  simp only [contractDet, boundaryContract, tensorSlices]
  ring

theorem boundaryDet_ne_zero_of_symbolicDet [Infinite K]
    (v : (Bool ⊕ τ → Bool) → K) (h : symbolicDet (tensorPolynomial v) ≠ 0) :
    boundaryDet (tensorSlices v) ≠ 0 := by
  have hex : ∃ t : τ → K, eval t (symbolicDet (tensorPolynomial v)) ≠ 0 := by
    by_contra hn
    push Not at hn
    apply h
    apply MvPolynomial.funext
    intro t
    simpa using hn t
  obtain ⟨t, ht⟩ := hex
  apply boundaryDet_ne_zero_of_affine (tensorSlices v) t
  simpa only [eval_symbolicDet_tensor] using ht

/-- A nonzero symbolic two-port minor is witnessed on any three-ray physical
product grid. No infinite field search or generic physical boundary is required. -/
theorem symbolicDet_detected_on_three_ray_grid [Infinite K]
    (v : (Bool ⊕ τ → Bool) → K) (h : symbolicDet (tensorPolynomial v) ≠ 0)
    (S : τ → Finset (K × K))
    (hnz : ∀ i w, w ∈ S i → ProjectiveGrid.NonzeroRay w)
    (hdist : ∀ i a, a ∈ S i → ∀ b, b ∈ S i → a ≠ b → ProjectiveGrid.DistinctRays a b)
    (hcard : ∀ i, 3 ≤ (S i).card) :
    ∃ p : τ → K × K, (∀ i, p i ∈ S i) ∧ contractDet (tensorSlices v) p ≠ 0 :=
  exists_nonzero_boundary_grid (tensorSlices v) (boundaryDet_ne_zero_of_symbolicDet v h)
    S hnz hdist hcard

end AmplitudeNorm.CompactUnary
