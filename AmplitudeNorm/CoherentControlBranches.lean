import AmplitudeNorm.CoherentControlSpectralSplit

/-! Literal computational postselection branches and sequential Gram inversion.
Every branch is an existing physical gadget; only the proved positive-word
limit supplies its inverse in original forward closure. -/
noncomputable section
namespace AmplitudeNorm.CoherentControl
open CompactUnary
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Nonnegative spectrum plus nonsingularity gives strict positivity. -/
theorem positive_definite_of_gram_det {n : ℕ} (A : QMatrix n)
    (hA : A.PosSemidef) (hd : A.det ≠ 0) : A.PosDef := by
  apply hA.isHermitian.posDef_iff_eigenvalues_pos.mpr
  intro i
  have hn : (hA.isHermitian.eigenvalues i : ℂ) ≠ 0 := by
    intro hi
    apply hd
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  exact lt_of_le_of_ne (hA.eigenvalues_nonneg i) (by exact_mod_cast Ne.symm hn)

/-- One actual computational measurement step, with both children full rank. -/
theorem pinFirst_gram_inverses {G : Library} {n : ℕ}
    (T : Gadget (DaggerLibrary.library G) 1 (n + 1)) (b : Bool)
    (h₀ : (gramGadget (pinFirst T b)).matrix.det ≠ 0)
    (h₁ : (gramGadget (pinFirst T (!b))).matrix.det ≠ 0)
    (hparent : (gramGadget T).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1) :
    (gramGadget (pinFirst T b)).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
    (gramGadget (pinFirst T (!b))).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  apply positive_children_inverse_mem (PhysicalFlowClosure.physicalClosure G 1)
    isClosed_closure (fun c hc M hM => physicalClosure_smul hM c hc)
    _ _ (positive_definite_of_gram_det _ (gramGadget_positive _) h₀)
    (positive_definite_of_gram_det _ (gramGadget_positive _) h₁)
    (PhysicalFlowClosure.dagger_gadget_mem _) (PhysicalFlowClosure.dagger_gadget_mem _)
  simpa only [gram_pinFirst_complete_at] using hparent

/-- Retain the final live wire while literally pinning the preceding outputs. -/
def pinToUnary {G : Library} : (n : ℕ) →
    Gadget (DaggerLibrary.library G) 1 (n + 1) → Bits n →
    Gadget (DaggerLibrary.library G) 1 1
  | 0, T, _ => T
  | n + 1, T, b => pinToUnary n (pinFirst T (b 0)) (fun i => b i.succ)

/-- Full rank is required on both physical children at each chosen prefix.
The base condition records full rank of the final unary. -/
def FullRankBranch {G : Library} : (n : ℕ) →
    Gadget (DaggerLibrary.library G) 1 (n + 1) → Bits n → Prop
  | 0, T, _ => (gramGadget T).matrix.det ≠ 0
  | n + 1, T, b =>
      (gramGadget (pinFirst T (b 0))).matrix.det ≠ 0 ∧
      (gramGadget (pinFirst T (!(b 0)))).matrix.det ≠ 0 ∧
      FullRankBranch n (pinFirst T (b 0)) (fun i => b i.succ)

/-- Prefix inverse availability is propagated by induction through actual
full-rank computational siblings, without adding a formal inverse constructor. -/
theorem fullRankBranch_final_gram {G : Library} (n : ℕ)
    (T : Gadget (DaggerLibrary.library G) 1 (n + 1)) (b : Bits n)
    (hfull : FullRankBranch n T b)
    (hparent : (gramGadget T).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1) :
    (gramGadget (pinToUnary n T b)).matrix.det ≠ 0 ∧
    (gramGadget (pinToUnary n T b)).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  induction n with
  | zero => exact ⟨hfull, hparent⟩
  | succ n ih =>
    obtain ⟨h₀, h₁, hnext⟩ := hfull
    have hchild := (pinFirst_gram_inverses T (b 0) h₀ h₁ hparent).1
    exact ih _ _ hnext hchild

/-- The inverse at the final square branch is a physical composition of the
inverse Gram limit with the actual dagger of the branch. -/
theorem unary_inverse_of_gram_inverse {G : Library}
    (T : Gadget (DaggerLibrary.library G) 1 1)
    (hd : (gramGadget T).matrix.det ≠ 0)
    (hgram : (gramGadget T).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1) :
    T.matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  have hleft : ((gramGadget T).matrix⁻¹ * T.matrix.conjTranspose) * T.matrix = 1 := by
    rw [Matrix.mul_assoc, ← gramGadget_matrix]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)
  rw [Matrix.inv_eq_left_inv hleft]
  apply (PhysicalFlowClosure.physicalClosure G 1).mul_mem hgram
  simpa only [DaggerLibrary.daggerGadget_matrix] using
    (PhysicalFlowClosure.dagger_gadget_mem (DaggerLibrary.daggerGadget T))

/-- Full-rank orthogonal computational branches from an available scalar
isometry are reversible in genuine original-forward projective closure. -/
theorem fullRankBranch_reversible {G : Library} (n : ℕ)
    (T : Gadget (DaggerLibrary.library G) 1 (n + 1)) (b : Bits n)
    (c : ℝ) (hc : 0 < c) (hiso : (gramGadget T).matrix = (c : ℂ) • 1)
    (hfull : FullRankBranch n T b) :
    (pinToUnary n T b).matrix ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
    (pinToUnary n T b).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  have hparent : (gramGadget T).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
    rw [hiso]
    exact scalar_inverse_mem (PhysicalFlowClosure.physicalClosure G 1)
      (fun z hz M hM => physicalClosure_smul hM z hz) _ (by exact_mod_cast ne_of_gt hc)
  obtain ⟨hd, hgram⟩ := fullRankBranch_final_gram n T b hfull hparent
  exact ⟨PhysicalFlowClosure.dagger_gadget_mem _, unary_inverse_of_gram_inverse _ hd hgram⟩

end AmplitudeNorm.CoherentControl
