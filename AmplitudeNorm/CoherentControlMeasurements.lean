import AmplitudeNorm.CoherentControlBranches

/-! Directed physical contractions against actual unary effects. Orthogonal
measurement completeness is a matrix identity between separate actual branches,
not a gate constructor or a physical change of basis. -/
noncomputable section
namespace AmplitudeNorm.CoherentControl
open CompactUnary CircuitTensor
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Consume the first live wire using an actual effect, retaining all others. -/
def consumeFirst {G : Library} (e : Gadget G 1 0) (n : ℕ) : Gadget G (n + 1) n :=
  LiveWireNetwork.rewire (GadgetTensor.tensor e (GadgetNetwork.identity G n))
    (finCongr (Nat.add_comm 1 n)) (finCongr (Nat.zero_add n))

@[simp] theorem consumeFirst_matrix {G : Library} (e : Gadget G 1 0) (n : ℕ)
    (y : Bits n) (x : Bits (n + 1)) :
    (consumeFirst e n).matrix y x =
      e.matrix Fin.elim0 (fun _ => x 0) * (1 : QMatrix n) y (fun i => x i.succ) := by
  rw [consumeFirst, LiveWireNetwork.rewire_matrix, GadgetTensor.tensor_matrix,
    GadgetNetwork.identity_matrix]
  have hin : ((x ∘ finCongr (Nat.add_comm 1 n)) ∘ left 1 n) = fun _ => x 0 := by
    funext i
    apply congrArg x
    apply Fin.ext
    simp [left, finCongr]
  have hout : ((y ∘ finCongr (Nat.zero_add n)) ∘ right 0 n) = y := by
    funext i
    apply congrArg y
    apply Fin.ext
    simp [right, finCongr]
  have htail : ((x ∘ finCongr (Nat.add_comm 1 n)) ∘ right 1 n) = fun i => x i.succ := by
    funext i
    apply congrArg x
    apply Fin.ext
    simp [right, finCongr]
  change e.matrix _ _ * (1 : QMatrix n) _ _ = _
  rw [hin, hout, htail]
  congr 2
  exact Subsingleton.elim _ _

/-- Apply an actual unary effect at the next output, not a formal tensor trace. -/
def measureFirst {G : Library} {m n : ℕ} (T : Gadget G m (n + 1))
    (e : Gadget G 1 0) : Gadget G m n :=
  GadgetComposition.compose T (consumeFirst e n)

@[simp] theorem measureFirst_matrix {G : Library} {m n : ℕ}
    (T : Gadget G m (n + 1)) (e : Gadget G 1 0) (y : Bits n) (x : Bits m) :
    (measureFirst T e).matrix y x =
      e.matrix Fin.elim0 (fun _ => false) * T.matrix (Fin.cons false y) x +
      e.matrix Fin.elim0 (fun _ => true) * T.matrix (Fin.cons true y) x := by
  classical
  rw [measureFirst, GadgetComposition.compose_matrix, Matrix.mul_apply]
  simp only [consumeFirst_matrix]
  rw [sum_bits_cons]
  simp only [Fin.cons_zero, Fin.cons_succ]
  change (∑ z : Bits n, e.matrix Fin.elim0 (fun _ => false) * (1 : QMatrix n) y z *
      T.matrix (Fin.cons false z) x) +
    (∑ z : Bits n, e.matrix Fin.elim0 (fun _ => true) * (1 : QMatrix n) y z *
      T.matrix (Fin.cons true z) x) = _
  simp [Matrix.one_apply, mul_ite, ite_mul]

/-- Two available effects resolving the identity give exactly the parent Gram.
The two branch matrices are constructed independently by `measureFirst`. -/
theorem measureFirst_gram_complete {G : Library} {m n : ℕ}
    (T : Gadget (DaggerLibrary.library G) m (n + 1))
    (e f : Gadget (DaggerLibrary.library G) 1 0)
    (hcomplete : e.matrix.conjTranspose * e.matrix + f.matrix.conjTranspose * f.matrix = 1) :
    (gramGadget (measureFirst T e)).matrix + (gramGadget (measureFirst T f)).matrix =
      (gramGadget T).matrix := by
  have hc (a b : Bool) :
      star (e.matrix Fin.elim0 (fun _ => a)) * e.matrix Fin.elim0 (fun _ => b) +
      star (f.matrix Fin.elim0 (fun _ => a)) * f.matrix Fin.elim0 (fun _ => b) =
      if a = b then 1 else 0 := by
    have h := congrArg (fun M : QMatrix 1 => M (fun _ => a) (fun _ => b)) hcomplete
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_subsingleton _ Fin.elim0, Matrix.one_apply, funext_iff, forall_const,
      show (default : Bits 0) = Fin.elim0 from Subsingleton.elim _ _] using h
  rw [gramGadget_matrix, gramGadget_matrix, gramGadget_matrix]
  ext y x
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    measureFirst_matrix, star_add, star_mul]
  rw [← Finset.sum_add_distrib, sum_bits_cons, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  have h00 := hc false false
  have h01 := hc false true
  have h10 := hc true false
  have h11 := hc true true
  simp only [ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false] at h00 h01 h10 h11
  linear_combination
    star (T.matrix (Fin.cons false z) y) * T.matrix (Fin.cons false z) x * h00 +
    star (T.matrix (Fin.cons false z) y) * T.matrix (Fin.cons true z) x * h01 +
    star (T.matrix (Fin.cons true z) y) * T.matrix (Fin.cons false z) x * h10 +
    star (T.matrix (Fin.cons true z) y) * T.matrix (Fin.cons true z) x * h11

/-- Full-rank orthogonal actual-effect children inherit physical inverses. -/
theorem measureFirst_gram_inverses {G : Library} {n : ℕ}
    (T : Gadget (DaggerLibrary.library G) 1 (n + 1))
    (e f : Gadget (DaggerLibrary.library G) 1 0)
    (hcomplete : e.matrix.conjTranspose * e.matrix + f.matrix.conjTranspose * f.matrix = 1)
    (he : (gramGadget (measureFirst T e)).matrix.det ≠ 0)
    (hf : (gramGadget (measureFirst T f)).matrix.det ≠ 0)
    (hp : (gramGadget T).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1) :
    (gramGadget (measureFirst T e)).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
    (gramGadget (measureFirst T f)).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  apply positive_children_inverse_mem (PhysicalFlowClosure.physicalClosure G 1)
    isClosed_closure (fun c hc M hM => physicalClosure_smul hM c hc)
    _ _ (positive_definite_of_gram_det _ (gramGadget_positive _) he)
    (positive_definite_of_gram_det _ (gramGadget_positive _) hf)
    (PhysicalFlowClosure.dagger_gadget_mem _) (PhysicalFlowClosure.dagger_gadget_mem _)
  simpa only [measureFirst_gram_complete T e f hcomplete] using hp

/-- Weighted orthogonal completeness accommodates the actual nonunit success
amplitudes of preparable boundary rays. No physical normalization is required. -/
theorem measureFirst_gram_complete_weighted {G : Library} {m n : ℕ}
    (T : Gadget (DaggerLibrary.library G) m (n + 1))
    (e f : Gadget (DaggerLibrary.library G) 1 0) (r s : ℝ)
    (hcomplete : (r : ℂ) • (e.matrix.conjTranspose * e.matrix) +
      (s : ℂ) • (f.matrix.conjTranspose * f.matrix) = 1) :
    (r : ℂ) • (gramGadget (measureFirst T e)).matrix +
      (s : ℂ) • (gramGadget (measureFirst T f)).matrix = (gramGadget T).matrix := by
  have hc (a b : Bool) :
      (r : ℂ) * (star (e.matrix Fin.elim0 (fun _ => a)) * e.matrix Fin.elim0 (fun _ => b)) +
      (s : ℂ) * (star (f.matrix Fin.elim0 (fun _ => a)) * f.matrix Fin.elim0 (fun _ => b)) =
      if a = b then 1 else 0 := by
    have h := congrArg (fun M : QMatrix 1 => M (fun _ => a) (fun _ => b)) hcomplete
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_subsingleton _ Fin.elim0, Matrix.one_apply, funext_iff,
      forall_const, show (default : Bits 0) = Fin.elim0 from Subsingleton.elim _ _] using h
  rw [gramGadget_matrix, gramGadget_matrix, gramGadget_matrix]
  ext y x
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, measureFirst_matrix, star_add, star_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, sum_bits_cons, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  have h00 := hc false false
  have h01 := hc false true
  have h10 := hc true false
  have h11 := hc true true
  simp only [ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false] at h00 h01 h10 h11
  linear_combination
    star (T.matrix (Fin.cons false z) y) * T.matrix (Fin.cons false z) x * h00 +
    star (T.matrix (Fin.cons false z) y) * T.matrix (Fin.cons true z) x * h01 +
    star (T.matrix (Fin.cons true z) y) * T.matrix (Fin.cons false z) x * h10 +
    star (T.matrix (Fin.cons true z) y) * T.matrix (Fin.cons true z) x * h11

/-- Undo external normalization of an already available inverse. -/
theorem inverse_of_scaled_inverse_mem (S : Submonoid (QMatrix 1))
    (hscale : ∀ c : ℂ, c ≠ 0 → ∀ M ∈ S, c • M ∈ S)
    (A : QMatrix 1) (hd : A.det ≠ 0) (c : ℂ) (hc : c ≠ 0)
    (hi : (c • A)⁻¹ ∈ S) : A⁻¹ ∈ S := by
  have hcd : IsUnit (c • A).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) hd
  have he : (c • (c • A)⁻¹) * A = 1 := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul]
    exact Matrix.nonsing_inv_mul _ hcd
  rw [Matrix.inv_eq_left_inv he]
  exact hscale c hc _ hi

/-- Full-rank orthogonal rays need only be physically available up to their
ordinary success amplitudes: the positive normalization weights are external. -/
theorem measureFirst_weighted_gram_inverses {G : Library} {n : ℕ}
    (T : Gadget (DaggerLibrary.library G) 1 (n + 1))
    (e f : Gadget (DaggerLibrary.library G) 1 0) (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hcomplete : (r : ℂ) • (e.matrix.conjTranspose * e.matrix) +
      (s : ℂ) • (f.matrix.conjTranspose * f.matrix) = 1)
    (he : (gramGadget (measureFirst T e)).matrix.det ≠ 0)
    (hf : (gramGadget (measureFirst T f)).matrix.det ≠ 0)
    (hp : (gramGadget T).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1) :
    (gramGadget (measureFirst T e)).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
    (gramGadget (measureFirst T f)).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  let A := (gramGadget (measureFirst T e)).matrix
  let B := (gramGadget (measureFirst T f)).matrix
  have hA : A.PosDef := positive_definite_of_gram_det _ (gramGadget_positive _) he
  have hB : B.PosDef := positive_definite_of_gram_det _ (gramGadget_positive _) hf
  have hrC : (0 : ℂ) < r := by exact_mod_cast hr
  have hsC : (0 : ℂ) < s := by exact_mod_cast hs
  have haS : (r : ℂ) • A ∈ PhysicalFlowClosure.physicalClosure G 1 :=
    physicalClosure_smul (PhysicalFlowClosure.dagger_gadget_mem _) _ (ne_of_gt hrC)
  have hbS : (s : ℂ) • B ∈ PhysicalFlowClosure.physicalClosure G 1 :=
    physicalClosure_smul (PhysicalFlowClosure.dagger_gadget_mem _) _ (ne_of_gt hsC)
  have hpS : ((r : ℂ) • A + (s : ℂ) • B)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
    simpa only [A, B, measureFirst_gram_complete_weighted T e f r s hcomplete] using hp
  obtain ⟨hiA, hiB⟩ := positive_children_inverse_mem (PhysicalFlowClosure.physicalClosure G 1)
    isClosed_closure (fun c hc M hM => physicalClosure_smul hM c hc)
    _ _ (hA.smul hrC) (hB.smul hsC) haS hbS hpS
  exact ⟨inverse_of_scaled_inverse_mem _ (fun c hc M hM => physicalClosure_smul hM c hc)
      A he _ (ne_of_gt hrC) hiA,
    inverse_of_scaled_inverse_mem _ (fun c hc M hM => physicalClosure_smul hM c hc)
      B hf _ (ne_of_gt hsC) hiB⟩

end AmplitudeNorm.CoherentControl
