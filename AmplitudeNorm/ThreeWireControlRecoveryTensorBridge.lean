import AmplitudeNorm.ThreeWireControlRecoverySupport

/-! Identifies the exact binary Pauli expansion with the real I/X/Z/J tensor
factors used by the physical pinning proof. -/
noncomputable section
namespace AmplitudeNorm.ThreeWireControlRecovery
open PauliCentralizer PauliAlgebra ConditionalHopping
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}

def tensorAxis (a b : Bits n) (i : Fin n) : Matrix Bool Bool ℂ :=
  if a i then (if b i then localJ else localX) else (if b i then z else 1)

theorem tensorAxis_entry (a b : Bits n) (i : Fin n) (y x : Bool) :
    tensorAxis a b i y x =
      (if b i && y then (-1 : ℂ) else 1) *
      (if y = Bool.xor (a i) x then 1 else 0) := by
  cases ha : a i <;> cases hb : b i <;> cases y <;> cases x <;>
    norm_num [tensorAxis, ha, hb, localJ, localX, z, lower, raise,
      Matrix.single_apply, Matrix.diagonal_apply, Matrix.one_apply]

theorem tensorAxis_product (a b : Bits n) : productMatrix (tensorAxis a b) = Z b * X a := by
  classical
  ext y x
  simp only [productMatrix, tensorAxis_entry]
  rw [Finset.prod_mul_distrib]
  rw [Z_mul, X_apply]
  change sign b y * (∏ i, if y i = Bool.xor (a i) (x i) then (1 : ℂ) else 0) = _
  rw [Finset.prod_boole]
  have he : (∀ i ∈ (Finset.univ : Finset (Fin n)), y i = Bool.xor (a i) (x i)) ↔ y = xorBits a x := by
    simp only [Finset.mem_univ, forall_true_left]
    exact funext_iff.symm
  simp only [he]

theorem tensorAxis_product_XZ (a b : Bits n) :
    productMatrix (tensorAxis a b) = sign b a • (X a * Z b) := by
  rw [tensorAxis_product, ZX_commute]

theorem tensorAxis_cases (a b : Bits n) (i : Fin n) :
    tensorAxis a b i = 1 ∨ IsAxisFactor (tensorAxis a b i) := by
  cases ha : a i <;> cases hb : b i <;> simp [tensorAxis, ha, hb, IsAxisFactor]

theorem tensorAxis_ne_one (a b : Bits n) (i : Fin n)
    (hi : i ∈ pauliSupport (a,b)) : tensorAxis a b i ≠ 1 := by
  have hh : a i = true ∨ b i = true := (Finset.mem_filter.mp hi).2
  intro he
  cases ha : a i <;> cases hb : b i
  · simp [ha, hb] at hh
  · have h := congrArg (fun M : Matrix Bool Bool ℂ => M true true) he
    norm_num [tensorAxis, ha, hb, z, Matrix.diagonal_apply] at h
  · have h := congrArg (fun M : Matrix Bool Bool ℂ => M false false) he
    norm_num [tensorAxis, ha, hb, localX, lower, raise, Matrix.single_apply] at h
  · have h := congrArg (fun M : Matrix Bool Bool ℂ => M false false) he
    norm_num [tensorAxis, ha, hb, localJ, lower, raise, Matrix.single_apply] at h

theorem tensorAxis_mem (H : LieSubalgebra ℝ (QMatrix n)) (a b : Bits n)
    (hP : X a * Z b ∈ H) : productMatrix (tensorAxis a b) ∈ H := by
  rw [tensorAxis_product_XZ]
  rcases sign_eq_one_or_neg_one b a with h | h
  · rw [h, one_smul]; exact hP
  · rw [h, neg_one_smul]; exact H.neg_mem hP

/-- A genuine nonlocal Pauli direction, once normalized, gives actual XX control.
No tensor expansion, spectator coefficient, or pinning hypothesis remains. -/
theorem pairXX_of_nonlocal_Pauli {G : Library} (a b : Bits n)
    (hP : X a * Z b ∈ PhysicalFlowClosure.physicalLie G n)
    (hs : 2 ≤ (pauliSupport (a,b)).card)
    (hZ : ∀ i, atSite i z ∈ PhysicalFlowClosure.physicalLie G n)
    (hX : ∀ i, atSite i localX ∈ PhysicalFlowClosure.physicalLie G n) :
    pairXX ∈ PhysicalFlowClosure.physicalLie G 2 := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hs
  let p := pairPorts i j hij
  apply pairXX_of_axis_product (tensorAxis a b) (tensorAxis_mem _ a b hP)
    hZ hX (tensorAxis_cases a b) p
  · exact tensorAxis_ne_one a b i hi
  · exact tensorAxis_ne_one a b j hj

theorem atSite_X_eq (i : Fin n) : atSite i localX = X (siteBit i) := by
  have he : tensorAxis (siteBit i) (fun _ => false) =
      Function.update (fun _ => 1) i localX := by
    funext j
    by_cases hj : j = i
    · subst j; simp [tensorAxis, siteBit]
    · simp [tensorAxis, siteBit, hj, Function.update_of_ne hj]
  have h := tensorAxis_product (siteBit i) (fun _ => false)
  rw [he, Z_zero, one_mul] at h
  exact h

theorem atSite_Z_eq (i : Fin n) : atSite i z = Z (siteBit i) := by
  have he : tensorAxis (fun _ => false) (siteBit i) =
      Function.update (fun _ => 1) i z := by
    funext j
    by_cases hj : j = i
    · subst j; simp [tensorAxis, siteBit]
    · simp [tensorAxis, siteBit, hj, Function.update_of_ne hj]
  have h := tensorAxis_product (fun _ => false) (siteBit i)
  rw [he, X_zero, mul_one] at h
  exact h

theorem pauliCoefficient_real (M : QMatrix n) (hM : ∀ y x, (M y x).im = 0)
    (p : Bits n × Bits n) : (pauliCoefficient M p).im = 0 := by
  have hs : ∀ a b : Bits n, (sign a b).im = 0 := by
    intro a b
    rcases sign_eq_one_or_neg_one a b with h | h <;> rw [h] <;> simp
  have hpow : ∀ k : ℕ, ((2 : ℂ)^k).im = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ, Complex.mul_im, ih]
  have hscale : (((2 : ℂ)^n)⁻¹).im = 0 := by
    simp [Complex.inv_im, hpow]

  simp only [pauliCoefficient, Complex.mul_im, Complex.im_sum, hs, hM, mul_zero,
    zero_mul, add_zero, Finset.sum_const_zero, hscale]

/-- A real nonlocal actual Lie element now gives genuine XX automatically:
expansion, coefficient selection, real normalization, support conversion, and
computational pinning are all proved rather than supplied. -/
theorem pairXX_of_real_nonlocal {G : Library} (M : QMatrix n)
    (hM : M ∈ PhysicalFlowClosure.physicalLie G n)
    (hreal : ∀ y x, (M y x).im = 0) (hnonlocal : M ∉ localPauliSpace n)
    (hZ : ∀ i, Z (siteBit i) ∈ PhysicalFlowClosure.physicalLie G n)
    (hX : ∀ i, X (siteBit i) ∈ PhysicalFlowClosure.physicalLie G n) :
    pairXX ∈ PhysicalFlowClosure.physicalLie G 2 := by
  obtain ⟨p, hs, hc, hp⟩ := exists_nonlocal_pauli_mem _ hX hZ hM hnonlocal
  have hr := pauliCoefficient_real M hreal p
  have he : ((pauliCoefficient M p).re : ℂ) = pauliCoefficient M p := by
    apply Complex.ext <;> simp [hr]
  have hcre : (pauliCoefficient M p).re ≠ 0 := by
    intro hz
    apply hc
    rw [← he, hz, Complex.ofReal_zero]
  have hp' : (pauliCoefficient M p).re • (X p.1 * Z p.2) ∈ PhysicalFlowClosure.physicalLie G n := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change ((pauliCoefficient M p).re : ℂ) • (X p.1 * Z p.2) ∈ _
    rw [he]
    exact hp
  have hP := remove_real_coefficient _ _ hcre _ hp'
  exact pairXX_of_nonlocal_Pauli p.1 p.2 hP hs
    (fun i => (atSite_Z_eq i).symm ▸ hZ i) (fun i => (atSite_X_eq i).symm ▸ hX i)

/-- Complex unary controls normalize an arbitrary complex extracted coefficient
using a manufactured imaginary companion. No reality premise on M is needed. -/
theorem pairXX_of_complex_nonlocal {G : Library} (M : QMatrix n)
    (hM : M ∈ PhysicalFlowClosure.physicalLie G n) (hnonlocal : M ∉ localPauliSpace n)
    (hZ : ∀ i, Z (siteBit i) ∈ PhysicalFlowClosure.physicalLie G n)
    (hX : ∀ i, X (siteBit i) ∈ PhysicalFlowClosure.physicalLie G n)
    (hiZ : ∀ i, Complex.I • Z (siteBit i) ∈ PhysicalFlowClosure.physicalLie G n)
    (hiX : ∀ i, Complex.I • X (siteBit i) ∈ PhysicalFlowClosure.physicalLie G n) :
    pairXX ∈ PhysicalFlowClosure.physicalLie G 2 := by
  obtain ⟨p, hs, hc, hp⟩ := exists_nonlocal_pauli_mem _ hX hZ hM hnonlocal
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (pauliSupport p).card)
  have hactive : p.1 i = true ∨ p.2 i = true := (Finset.mem_filter.mp hi).2
  have hip : Complex.I • (pauliCoefficient M p • (X p.1 * Z p.2)) ∈
      PhysicalFlowClosure.physicalLie G n := by
    rcases hactive with ha | hb
    · apply imaginary_mem_of_local_control _ (Z (siteBit i)) _ (hZ i) (hiZ i) hp
      rw [quarterAd_complex_smul, quarterAd_site_Z]
      simp only [ha, ite_true]
    · apply imaginary_mem_of_local_control _ (X (siteBit i)) _ (hX i) (hiX i) hp
      rw [quarterAd_complex_smul, quarterAd_site_X]
      simp only [hb, ite_true]
  have hP := (remove_complex_coefficient _ _ hc _ hp hip).1
  exact pairXX_of_nonlocal_Pauli p.1 p.2 hP hs
    (fun i => (atSite_Z_eq i).symm ▸ hZ i) (fun i => (atSite_X_eq i).symm ▸ hX i)

end AmplitudeNorm.ThreeWireControlRecovery
