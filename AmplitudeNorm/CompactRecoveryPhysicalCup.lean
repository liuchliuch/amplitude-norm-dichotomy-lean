import AmplitudeNorm.CompactRecoveryCupPowers
import AmplitudeNorm.CompactUnaryActualPair

/-! A genuine compact entangled pair supplies the required twisted Choi
cup. Scalar-unitarity comes from no-filter, normalization is semantic, and
only an actual boundary permutation swaps the two legs. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer CompactUnary CircuitTensor

theorem rotated_pair_choi (s : Bits 2 → ℂ) :
    rotateState s = choiVector (marginalFlatten s) := by
  funext x
  change s (x ∘ finRotate 2) = s (join (x ∘ right 1 1) (x ∘ left 1 1))
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Every actual pair with positive scalar marginal is an actual Choi ray
of a unitary matrix, after swapping its two boundary labels. -/
theorem unitary_cup_of_scalar_marginal {G : Library} (S : Gadget G 0 2)
    (q : ℝ) (hq : 0 < q)
    (hS : marginalMatrix (fun x => S.matrix x Fin.elim0) = (q : ℂ) • 1) :
    ∃ (C : Gadget G 0 2) (W : QMatrix 1) (c : ℂ), c ≠ 0 ∧
      W.conjTranspose*W = 1 ∧ W*W.conjTranspose = 1 ∧
      (fun x => C.matrix x Fin.elim0) = c • choiVector W := by
  let A := marginalFlatten (fun x => S.matrix x Fin.elim0)
  let r : ℂ := Real.sqrt q
  have hr : r ≠ 0 := by dsimp [r]; exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hq)
  have hrr : r*r = (q : ℂ) := by
    dsimp [r]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq.le]
  have hstar : star r = r := by simp [r]
  have hgram : A*A.conjTranspose = (q : ℂ) • 1 := hS
  let W := r⁻¹ • A
  have hright : W*W.conjTranspose = 1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      star_inv₀, hstar, smul_smul, hgram, smul_smul, ← hrr]
    have hc : (r⁻¹*r⁻¹)*(r*r) = 1 := by field_simp
    rw [hc, one_smul]
  have hleft : W.conjTranspose*W = 1 := mul_eq_one_comm.mp hright
  refine ⟨rotateGadget S,W,r,hr,hleft,hright,?_⟩
  have he : (fun x => (rotateGadget S).matrix x Fin.elim0) = choiVector A := by
    funext x
    rw [rotateGadget_matrix, rotated_pair_choi]
  rw [he]
  change choiVector A = r • (r⁻¹ • choiVector A)
  rw [smul_smul, mul_inv_cancel₀ hr, one_smul]

/-- The cup premise follows directly from the original no-filter/coherence
hypotheses and one native non-product gate. -/
theorem exists_actual_unitary_cup {G : Library} (hG : ¬ G.HasUnaryFilter)
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence)
    (g : Fin G.gateCount) (hg : ¬ IsProductPreserving (G.matrix g)) :
    ∃ (C : Gadget (DaggerLibrary.library G) 0 2) (W : QMatrix 1) (c : ℂ), c ≠ 0 ∧
      W.conjTranspose*W = 1 ∧ W*W.conjTranspose = 1 ∧
      (fun x => C.matrix x Fin.elim0) = c • choiVector W := by
  obtain ⟨S,hd,q,hq,hS⟩ := exists_maximally_entangled_pair hG hcoh g hg
  exact unitary_cup_of_scalar_marginal S q hq hS

end AmplitudeNorm.CompactRecovery
