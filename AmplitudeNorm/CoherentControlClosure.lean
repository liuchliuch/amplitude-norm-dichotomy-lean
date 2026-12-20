import AmplitudeNorm.CoherentControlOrthogonalEffects

/-! Rectangular forward projective closure, with composition and adjoints
proved from literal circuit compilers. This supplies closure-valued boundary
rays without claiming that their normalization or inverses are physical gates. -/
noncomputable section
namespace AmplitudeNorm.CoherentControl
open CompactUnary
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

def rectangularActual (G : Library) (m n : ℕ) : Set (Matrix (Bits n) (Bits m) ℂ) :=
  {M | ∃ T : Gadget G m n, ∃ c : ℂ, c ≠ 0 ∧ c • T.matrix = M}

def rectangularClosure (G : Library) (m n : ℕ) : Set (Matrix (Bits n) (Bits m) ℂ) :=
  closure (rectangularActual G m n)

theorem square_rectangularClosure (G : Library) (n : ℕ) :
    rectangularClosure G n n = PhysicalFlowClosure.physicalClosure G n := rfl

theorem rectangular_actual_mem {G : Library} {m n : ℕ} (T : Gadget G m n) :
    T.matrix ∈ rectangularClosure G m n := subset_closure ⟨T, 1, one_ne_zero, by simp⟩

theorem rectangular_dagger_gadget_mem {G : Library} {m n : ℕ}
    (T : Gadget (DaggerLibrary.library G) m n) : T.matrix ∈ rectangularClosure G m n := by
  apply closure_mono ?_ (DaggerLibrary.gadget_mem_forward_closure T)
  rintro M ⟨C, rfl⟩
  exact ⟨(DaggerLibrary.signedGadget T).realize C, 1, one_ne_zero, by simp⟩

theorem rectangular_smul {G : Library} {m n : ℕ} {M : Matrix (Bits n) (Bits m) ℂ}
    (hM : M ∈ rectangularClosure G m n) (c : ℂ) (hc : c ≠ 0) :
    c • M ∈ rectangularClosure G m n := by
  have h := image_closure_subset_closure_image
    (show Continuous (fun A : Matrix (Bits n) (Bits m) ℂ => c • A) by fun_prop)
    (Set.mem_image_of_mem _ hM)
  apply closure_mono ?_ h
  rintro _ ⟨_, ⟨T, d, hd, rfl⟩, rfl⟩
  exact ⟨T, c*d, mul_ne_zero hc hd, by simp only [smul_smul]⟩

theorem rectangular_actual_mul {G : Library} {m n p : ℕ}
    {A : Matrix (Bits p) (Bits n) ℂ} {B : Matrix (Bits n) (Bits m) ℂ}
    (hA : A ∈ rectangularActual G n p) (hB : B ∈ rectangularActual G m n) :
    A * B ∈ rectangularActual G m p := by
  obtain ⟨T, c, hc, rfl⟩ := hA
  obtain ⟨U, d, hd, rfl⟩ := hB
  refine ⟨GadgetComposition.compose U T, c*d, mul_ne_zero hc hd, ?_⟩
  rw [GadgetComposition.compose_matrix]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

theorem rectangular_mul {G : Library} {m n p : ℕ}
    {A : Matrix (Bits p) (Bits n) ℂ} {B : Matrix (Bits n) (Bits m) ℂ}
    (hA : A ∈ rectangularClosure G n p) (hB : B ∈ rectangularClosure G m n) :
    A * B ∈ rectangularClosure G m p := by
  have hfixed (C : Matrix (Bits p) (Bits n) ℂ) (hC : C ∈ rectangularActual G n p) :
      C * B ∈ rectangularClosure G m p := by
    have h := image_closure_subset_closure_image
      (show Continuous (fun D : Matrix (Bits n) (Bits m) ℂ => C * D) by fun_prop)
      (Set.mem_image_of_mem _ hB)
    apply closure_mono ?_ h
    rintro _ ⟨D, hD, rfl⟩
    exact rectangular_actual_mul hC hD
  have h := image_closure_subset_closure_image
    (show Continuous (fun C : Matrix (Bits p) (Bits n) ℂ => C * B) by fun_prop)
    (Set.mem_image_of_mem _ hA)
  exact (closure_minimal (by rintro _ ⟨C, hC, rfl⟩; exact hfixed C hC) isClosed_closure) h

/-- Adjoint stability is derived by same-boundary forward approximation of
the finite auxiliary dagger circuit, then ordinary continuity. -/
theorem rectangular_adjoint {G : Library} {m n : ℕ} {M : Matrix (Bits n) (Bits m) ℂ}
    (hM : M ∈ rectangularClosure G m n) : M.conjTranspose ∈ rectangularClosure G n m := by
  have h := image_closure_subset_closure_image
    (show Continuous (Matrix.conjTranspose : Matrix (Bits n) (Bits m) ℂ →
      Matrix (Bits m) (Bits n) ℂ) by fun_prop) (Set.mem_image_of_mem _ hM)
  apply closure_minimal ?_ isClosed_closure h
  rintro _ ⟨_, ⟨T, c, hc, rfl⟩, rfl⟩
  have hd := rectangular_dagger_gadget_mem (DaggerLibrary.daggerGadget (DaggerLibrary.embedGadget T))
  rw [DaggerLibrary.daggerGadget_matrix, DaggerLibrary.embedGadget_matrix] at hd
  change (c • T.matrix).conjTranspose ∈ rectangularClosure G n m
  rw [Matrix.conjTranspose_smul]
  exact rectangular_smul hd (star c) (star_ne_zero.mpr hc)

/-- Even for a limiting rectangular branch, the Gram is in physical unary
closure by composition and adjoint completion, never by tracing a wire. -/
theorem rectangular_gram {G : Library} {n : ℕ} {T : Matrix (Bits n) (Bits 1) ℂ}
    (hT : T ∈ rectangularClosure G 1 n) :
    T.conjTranspose * T ∈ PhysicalFlowClosure.physicalClosure G 1 :=
  rectangular_mul (rectangular_adjoint hT) hT

/-- The same directed physical consuming map, on an arbitrary limiting effect. -/
def consumeMatrix (e : UnaryEffect) (n : ℕ) : Matrix (Bits n) (Bits (n+1)) ℂ :=
  fun y x => e Fin.elim0 (fun _ => x 0) * (1 : QMatrix n) y (fun i => x i.succ)

@[simp] theorem consumeMatrix_actual {G : Library} (e : Gadget G 1 0) (n : ℕ) :
    consumeMatrix e.matrix n = (consumeFirst e n).matrix := by
  ext y x
  exact (consumeFirst_matrix e n y x).symm

theorem consumeMatrix_continuous (n : ℕ) : Continuous (fun e => consumeMatrix e n) := by
  unfold consumeMatrix
  fun_prop

theorem consumeMatrix_available {G : Library} {e : UnaryEffect}
    (he : e ∈ rectangularClosure G 1 0) (n : ℕ) :
    consumeMatrix e n ∈ rectangularClosure G (n+1) n := by
  have h := image_closure_subset_closure_image (consumeMatrix_continuous n) (Set.mem_image_of_mem _ he)
  apply closure_mono ?_ h
  rintro _ ⟨_, ⟨E, c, hc, rfl⟩, rfl⟩
  refine ⟨consumeFirst E n, c, hc, ?_⟩
  ext y x
  simp only [Matrix.smul_apply, smul_eq_mul, consumeFirst_matrix, consumeMatrix]
  ring

/-- Actual effect contraction extends continuously to independently limiting
input branches and boundary effects. -/
def measureMatrix {n : ℕ} (T : Matrix (Bits (n+1)) (Bits 1) ℂ) (e : UnaryEffect) :
    Matrix (Bits n) (Bits 1) ℂ := consumeMatrix e n * T

theorem measureMatrix_available {G : Library} {n : ℕ}
    {T : Matrix (Bits (n+1)) (Bits 1) ℂ} {e : UnaryEffect}
    (hT : T ∈ rectangularClosure G 1 (n+1)) (he : e ∈ rectangularClosure G 1 0) :
    measureMatrix T e ∈ rectangularClosure G 1 n :=
  rectangular_mul (consumeMatrix_available he n) hT

@[simp] theorem measureMatrix_actual {G : Library} {n : ℕ}
    (T : Gadget G 1 (n+1)) (e : Gadget G 1 0) :
    measureMatrix T.matrix e.matrix = (measureFirst T e).matrix := by
  rw [measureMatrix, consumeMatrix_actual, measureFirst, GadgetComposition.compose_matrix]

@[simp] theorem measureMatrix_apply {n : ℕ}
    (T : Matrix (Bits (n+1)) (Bits 1) ℂ) (e : UnaryEffect) (y : Bits n) (x : Bits 1) :
    measureMatrix T e y x = e Fin.elim0 (fun _ => false) * T (Fin.cons false y) x +
      e Fin.elim0 (fun _ => true) * T (Fin.cons true y) x := by
  classical
  rw [measureMatrix, Matrix.mul_apply]
  simp only [consumeMatrix]
  rw [sum_bits_cons]
  simp only [Fin.cons_zero, Fin.cons_succ]
  change (∑ z : Bits n, e Fin.elim0 (fun _ => false) * (1 : QMatrix n) y z * T (Fin.cons false z) x) +
    (∑ z : Bits n, e Fin.elim0 (fun _ => true) * (1 : QMatrix n) y z * T (Fin.cons true z) x) = _
  simp [Matrix.one_apply, mul_ite, ite_mul]

/-- The directed contraction has the same weighted completeness identity for
limiting effects. The identity is proved entrywise, not by a trace primitive. -/
theorem measureMatrix_gram_complete {n : ℕ}
    (T : Matrix (Bits (n+1)) (Bits 1) ℂ) (e f : UnaryEffect) (r s : ℝ)
    (hcomplete : (r : ℂ) • (e.conjTranspose * e) + (s : ℂ) • (f.conjTranspose * f) = 1) :
    (r : ℂ) • ((measureMatrix T e).conjTranspose * measureMatrix T e) +
      (s : ℂ) • ((measureMatrix T f).conjTranspose * measureMatrix T f) = T.conjTranspose * T := by
  have hc (a b : Bool) :
      (r : ℂ) * (star (e Fin.elim0 (fun _ => a)) * e Fin.elim0 (fun _ => b)) +
      (s : ℂ) * (star (f Fin.elim0 (fun _ => a)) * f Fin.elim0 (fun _ => b)) =
      if a = b then 1 else 0 := by
    have h := congrArg (fun M : QMatrix 1 => M (fun _ => a) (fun _ => b)) hcomplete
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_subsingleton _ Fin.elim0, Matrix.one_apply,
      funext_iff, forall_const] using h
  ext y x
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, measureMatrix_apply, star_add, star_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, sum_bits_cons, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  have h00 := hc false false
  have h01 := hc false true
  have h10 := hc true false
  have h11 := hc true true
  simp only [ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false] at h00 h01 h10 h11
  linear_combination
    star (T (Fin.cons false z) y) * T (Fin.cons false z) x * h00 +
    star (T (Fin.cons false z) y) * T (Fin.cons true z) x * h01 +
    star (T (Fin.cons true z) y) * T (Fin.cons false z) x * h10 +
    star (T (Fin.cons true z) y) * T (Fin.cons true z) x * h11

/-- Full-rank orthogonal branches are reversible even when their boundary
rays are available only in genuine forward projective closure. -/
theorem closed_orthogonal_measurement_inverses {G : Library} {n : ℕ}
    (T : Matrix (Bits (n+1)) (Bits 1) ℂ) (e f : UnaryEffect)
    (hT : T ∈ rectangularClosure G 1 (n+1))
    (he : e ∈ rectangularClosure G 1 0) (hf : f ∈ rectangularClosure G 1 0)
    (he0 : e ≠ 0) (hf0 : f ≠ 0) (ho : ∑ x, e Fin.elim0 x * star (f Fin.elim0 x) = 0)
    (hed : ((measureMatrix T e).conjTranspose * measureMatrix T e).det ≠ 0)
    (hfd : ((measureMatrix T f).conjTranspose * measureMatrix T f).det ≠ 0)
    (hp : (T.conjTranspose * T)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1) :
    ((measureMatrix T e).conjTranspose * measureMatrix T e)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
    ((measureMatrix T f).conjTranspose * measureMatrix T f)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  let A := (measureMatrix T e).conjTranspose * measureMatrix T e
  let B := (measureMatrix T f).conjTranspose * measureMatrix T f
  let r := (effectMass e)⁻¹
  let s := (effectMass f)⁻¹
  have hr : (0 : ℂ) < r := by exact_mod_cast inv_pos.mpr (effectMass_pos e he0)
  have hs : (0 : ℂ) < s := by exact_mod_cast inv_pos.mpr (effectMass_pos f hf0)
  have hA : A.PosDef := positive_definite_of_gram_det _ (Matrix.posSemidef_conjTranspose_mul_self _) hed
  have hB : B.PosDef := positive_definite_of_gram_det _ (Matrix.posSemidef_conjTranspose_mul_self _) hfd
  have haS : (r : ℂ) • A ∈ PhysicalFlowClosure.physicalClosure G 1 :=
    physicalClosure_smul (rectangular_gram (measureMatrix_available hT he)) _ (ne_of_gt hr)
  have hbS : (s : ℂ) • B ∈ PhysicalFlowClosure.physicalClosure G 1 :=
    physicalClosure_smul (rectangular_gram (measureMatrix_available hT hf)) _ (ne_of_gt hs)
  have hcomplete : (r : ℂ) • A + (s : ℂ) • B = T.conjTranspose * T :=
    measureMatrix_gram_complete T e f r s (orthogonal_effects_complete e f he0 hf0 ho)
  obtain ⟨hiA, hiB⟩ := positive_children_inverse_mem (PhysicalFlowClosure.physicalClosure G 1)
    isClosed_closure (fun c hc M hM => physicalClosure_smul hM c hc)
    _ _ (hA.smul hr) (hB.smul hs) haS hbS (by rwa [hcomplete])
  exact ⟨inverse_of_scaled_inverse_mem _ (fun c hc M hM => physicalClosure_smul hM c hc)
      A hed _ (ne_of_gt hr) hiA,
    inverse_of_scaled_inverse_mem _ (fun c hc M hM => physicalClosure_smul hM c hc)
      B hfd _ (ne_of_gt hs) hiB⟩

/-- Inverse extraction at a limiting square branch uses a limit of physical
adjoints, not an implicit inverse or partial-trace operation. -/
theorem closed_unary_inverse_of_gram {G : Library} (T : QMatrix 1)
    (hT : T ∈ rectangularClosure G 1 1) (hd : (T.conjTranspose * T).det ≠ 0)
    (hgram : (T.conjTranspose * T)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1) :
    T⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  have hleft : ((T.conjTranspose * T)⁻¹ * T.conjTranspose) * T = 1 := by
    rw [Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)
  rw [Matrix.inv_eq_left_inv hleft]
  exact (PhysicalFlowClosure.physicalClosure G 1).mul_mem hgram (rectangular_adjoint hT)

/-- Repeated directed contraction of closure-valued effects. -/
def measureClosedToUnary : (n : ℕ) → Matrix (Bits (n+1)) (Bits 1) ℂ →
    (Fin n → UnaryEffect) → QMatrix 1
  | 0, T, _ => T
  | n+1, T, E => measureClosedToUnary n (measureMatrix T (E 0)) (fun i => E i.succ)

/-- The paper's full-column-rank condition, with orthogonal rays genuinely
available in closure at every measurement step. -/
def FullRankClosedBranch (G : Library) : (n : ℕ) → Matrix (Bits (n+1)) (Bits 1) ℂ →
    (Fin n → UnaryEffect) → (Fin n → UnaryEffect) → Prop
  | 0, T, _, _ => (T.conjTranspose * T).det ≠ 0
  | n+1, T, E, F =>
      E 0 ∈ rectangularClosure G 1 0 ∧ F 0 ∈ rectangularClosure G 1 0 ∧
      E 0 ≠ 0 ∧ F 0 ≠ 0 ∧
      (∑ x, E 0 Fin.elim0 x * star (F 0 Fin.elim0 x) = 0) ∧
      ((measureMatrix T (E 0)).conjTranspose * measureMatrix T (E 0)).det ≠ 0 ∧
      ((measureMatrix T (F 0)).conjTranspose * measureMatrix T (F 0)).det ≠ 0 ∧
      FullRankClosedBranch G n (measureMatrix T (E 0)) (fun i => E i.succ) (fun i => F i.succ)

/-- Sequential-Gram induction in genuine forward closure, including every
unnormalized physical success factor of every limiting boundary effect. -/
theorem closed_branch_final_gram {G : Library} (n : ℕ)
    (T : Matrix (Bits (n+1)) (Bits 1) ℂ) (E F : Fin n → UnaryEffect)
    (hT : T ∈ rectangularClosure G 1 (n+1)) (hfull : FullRankClosedBranch G n T E F)
    (hp : (T.conjTranspose * T)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1) :
    let A := measureClosedToUnary n T E
    A ∈ rectangularClosure G 1 1 ∧ (A.conjTranspose * A).det ≠ 0 ∧
      (A.conjTranspose * A)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  induction n with
  | zero => exact ⟨hT, hfull, hp⟩
  | succ n ih =>
    obtain ⟨he, hf, he0, hf0, ho, hed, hfd, hnext⟩ := hfull
    have hchild := (closed_orthogonal_measurement_inverses T (E 0) (F 0)
      hT he hf he0 hf0 ho hed hfd hp).1
    exact ih _ _ _ (measureMatrix_available hT he) hnext hchild

/-- Full sequential-Gram reversibility for the paper's closure-available
orthogonal boundaries. The resulting unary and its matrix inverse both lie in
the original forward projective closure; no inverse is granted as a gate. -/
theorem full_rank_closed_orthogonal_branch_reversible {G : Library} (n : ℕ)
    (T : Matrix (Bits (n+1)) (Bits 1) ℂ) (E F : Fin n → UnaryEffect)
    (hT : T ∈ rectangularClosure G 1 (n+1))
    (c : ℝ) (hc : 0 < c) (hiso : T.conjTranspose * T = (c : ℂ) • 1)
    (hfull : FullRankClosedBranch G n T E F) :
    measureClosedToUnary n T E ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
    (measureClosedToUnary n T E)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  have hp : (T.conjTranspose * T)⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
    rw [hiso]
    exact scalar_inverse_mem (PhysicalFlowClosure.physicalClosure G 1)
      (fun z hz M hM => physicalClosure_smul hM z hz) _ (by exact_mod_cast ne_of_gt hc)
  obtain ⟨hA, hd, hgram⟩ := closed_branch_final_gram n T E F hT hfull hp
  exact ⟨hA, closed_unary_inverse_of_gram _ hA hd hgram⟩

end AmplitudeNorm.CoherentControl
