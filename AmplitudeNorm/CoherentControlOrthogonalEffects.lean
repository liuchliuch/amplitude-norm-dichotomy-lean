import AmplitudeNorm.CoherentControlMeasurements

/-! Nonzero orthogonal actual effects automatically satisfy weighted measurement
completeness. Their physical success amplitudes are retained, with normalization
used only as external projective scalars. -/
noncomputable section
namespace AmplitudeNorm.CoherentControl
open CompactUnary
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

abbrev UnaryEffect := Matrix (Bits 0) (Bits 1) ℂ

def effectMass (e : UnaryEffect) : ℝ := ∑ x, Complex.normSq (e Fin.elim0 x)

theorem effectMass_pos (e : UnaryEffect) (he : e ≠ 0) : 0 < effectMass e := by
  have hx : ∃ x, e Fin.elim0 x ≠ 0 := by
    by_contra hn
    push Not at hn
    apply he
    ext z x
    have hz : z = Fin.elim0 := Subsingleton.elim _ _
    simpa only [hz, Matrix.zero_apply] using hn x
  obtain ⟨x, hx⟩ := hx
  exact Finset.sum_pos' (fun y _ => Complex.normSq_nonneg _) ⟨x, Finset.mem_univ _, Complex.normSq_pos.mpr hx⟩

def effectRows (e f : UnaryEffect) : QMatrix 1 :=
  fun y x => if y 0 then f Fin.elim0 x else e Fin.elim0 x

theorem effectRows_right_gram (e f : UnaryEffect)
    (ho : ∑ x, e Fin.elim0 x * star (f Fin.elim0 x) = 0) :
    effectRows e f * (effectRows e f).conjTranspose =
      Matrix.diagonal (fun y : Bits 1 => ((if y 0 then effectMass f else effectMass e : ℝ) : ℂ)) := by
  have normsum (v : UnaryEffect) : ∑ x, v Fin.elim0 x * star (v Fin.elim0 x) =
      (effectMass v : ℂ) := by
    simp only [effectMass, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [mul_comm]
    exact (Complex.normSq_eq_conj_mul_self (z := v Fin.elim0 x)).symm
  have hor : ∑ x, f Fin.elim0 x * star (e Fin.elim0 x) = 0 := by
    have h := congrArg star ho
    simpa only [star_sum, star_mul, star_star, star_zero, mul_comm] using h
  ext y x
  have hy : y = fun _ => y 0 := funext (fun i => congrArg y (Subsingleton.elim i 0))
  have hx : x = fun _ => x 0 := funext (fun i => congrArg x (Subsingleton.elim i 0))
  rw [hy, hx]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, effectRows,
      Bool.false_eq_true, ↓reduceIte, Matrix.diagonal_apply, ite_true,
      show (fun _ : Fin 1 => false) ≠ (fun _ => true) from by decide,
      show (fun _ : Fin 1 => true) ≠ (fun _ => false) from by decide,
      ite_false] <;> first | exact normsum e | exact normsum f | exact ho | exact hor

/-- The normalized resolutions of two orthogonal nonzero rays sum to I.
This is a two-dimensional operator theorem, not a physical summation operation. -/
theorem orthogonal_effects_complete (e f : UnaryEffect) (he : e ≠ 0) (hf : f ≠ 0)
    (ho : ∑ x, e Fin.elim0 x * star (f Fin.elim0 x) = 0) :
    (((effectMass e)⁻¹ : ℝ) : ℂ) • (e.conjTranspose * e) +
      (((effectMass f)⁻¹ : ℝ) : ℂ) • (f.conjTranspose * f) = 1 := by
  let R := effectRows e f
  let D : QMatrix 1 := Matrix.diagonal (fun y =>
    ((if y 0 then (effectMass f)⁻¹ else (effectMass e)⁻¹ : ℝ) : ℂ))
  have heC : (effectMass e : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (effectMass_pos e he)
  have hfC : (effectMass f : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (effectMass_pos f hf)
  have hR : R * (R.conjTranspose * D) = 1 := by
    rw [← Matrix.mul_assoc, effectRows_right_gram e f ho]
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    ext y x
    by_cases hyx : y = x
    · subst x
      cases h : y 0 <;> simp [h, heC, hfC]
    · simp [Matrix.diagonal_apply, Matrix.one_apply, hyx]
  have hrev : R.conjTranspose * D * R = 1 := mul_eq_one_comm.mp hR
  rw [← hrev, Matrix.mul_assoc]
  ext y x
  rw [Matrix.mul_apply, unary_sum]
  simp only [D, Matrix.diagonal_mul, R, Matrix.conjTranspose_apply, effectRows,
    Bool.false_eq_true, ↓reduceIte, Complex.ofReal_inv]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_subsingleton _ Fin.elim0]
  ring

/-- Actual orthogonal boundary effects, with no equal-norm or unit-success
premise, yield reversible full-rank measurement children. -/
theorem orthogonal_measurement_gram_inverses {G : Library} {n : ℕ}
    (T : Gadget (DaggerLibrary.library G) 1 (n + 1))
    (e f : Gadget (DaggerLibrary.library G) 1 0) (he0 : e.matrix ≠ 0) (hf0 : f.matrix ≠ 0)
    (ho : ∑ x, e.matrix Fin.elim0 x * star (f.matrix Fin.elim0 x) = 0)
    (he : (gramGadget (measureFirst T e)).matrix.det ≠ 0)
    (hf : (gramGadget (measureFirst T f)).matrix.det ≠ 0)
    (hp : (gramGadget T).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1) :
    (gramGadget (measureFirst T e)).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
    (gramGadget (measureFirst T f)).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  exact measureFirst_weighted_gram_inverses T e f (effectMass e.matrix)⁻¹ (effectMass f.matrix)⁻¹
    (inv_pos.mpr (effectMass_pos _ he0)) (inv_pos.mpr (effectMass_pos _ hf0))
    (orthogonal_effects_complete _ _ he0 hf0 ho) he hf hp

/-- A finite sequence of actual orthogonal-effect measurements, retaining the
last wire. Opposite outcomes are used to certify reversibility, not summed. -/
def measureToUnary {G : Library} : (n : ℕ) →
    Gadget (DaggerLibrary.library G) 1 (n + 1) →
    (Fin n → Gadget (DaggerLibrary.library G) 1 0) →
    Gadget (DaggerLibrary.library G) 1 1
  | 0, T, _ => T
  | n + 1, T, E => measureToUnary n (measureFirst T (E 0)) (fun i => E i.succ)

/-- All hypotheses concern actual effects, their elementary orthogonality,
and the full column rank of actual sibling branches. -/
def FullRankOrthogonalBranch {G : Library} : (n : ℕ) →
    Gadget (DaggerLibrary.library G) 1 (n + 1) →
    (Fin n → Gadget (DaggerLibrary.library G) 1 0) →
    (Fin n → Gadget (DaggerLibrary.library G) 1 0) → Prop
  | 0, T, _, _ => (gramGadget T).matrix.det ≠ 0
  | n + 1, T, E, F =>
      (E 0).matrix ≠ 0 ∧ (F 0).matrix ≠ 0 ∧
      (∑ x, (E 0).matrix Fin.elim0 x * star ((F 0).matrix Fin.elim0 x) = 0) ∧
      (gramGadget (measureFirst T (E 0))).matrix.det ≠ 0 ∧
      (gramGadget (measureFirst T (F 0))).matrix.det ≠ 0 ∧
      FullRankOrthogonalBranch n (measureFirst T (E 0)) (fun i => E i.succ) (fun i => F i.succ)

/-- The sequential-Gram induction for actual orthogonal rays, allowing unequal
physical preparation norms and arbitrary postselection success amplitudes. -/
theorem orthogonal_branch_final_gram {G : Library} (n : ℕ)
    (T : Gadget (DaggerLibrary.library G) 1 (n + 1))
    (E F : Fin n → Gadget (DaggerLibrary.library G) 1 0)
    (hfull : FullRankOrthogonalBranch n T E F)
    (hp : (gramGadget T).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1) :
    (gramGadget (measureToUnary n T E)).matrix.det ≠ 0 ∧
    (gramGadget (measureToUnary n T E)).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  induction n with
  | zero => exact ⟨hfull, hp⟩
  | succ n ih =>
    obtain ⟨he0, hf0, ho, he, hf, hnext⟩ := hfull
    have hchild := (orthogonal_measurement_gram_inverses T (E 0) (F 0) he0 hf0 ho he hf hp).1
    exact ih _ _ _ hnext hchild

/-- Every full-rank actual orthogonal branch of an available scalar isometry
has its ordinary matrix inverse in original-forward scalar-saturated closure. -/
theorem orthogonal_branch_reversible {G : Library} (n : ℕ)
    (T : Gadget (DaggerLibrary.library G) 1 (n + 1))
    (E F : Fin n → Gadget (DaggerLibrary.library G) 1 0)
    (c : ℝ) (hc : 0 < c) (hiso : (gramGadget T).matrix = (c : ℂ) • 1)
    (hfull : FullRankOrthogonalBranch n T E F) :
    (measureToUnary n T E).matrix ∈ PhysicalFlowClosure.physicalClosure G 1 ∧
    (measureToUnary n T E).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
  have hp : (gramGadget T).matrix⁻¹ ∈ PhysicalFlowClosure.physicalClosure G 1 := by
    rw [hiso]
    exact scalar_inverse_mem (PhysicalFlowClosure.physicalClosure G 1)
      (fun z hz M hM => physicalClosure_smul hM z hz) _ (by exact_mod_cast ne_of_gt hc)
  obtain ⟨hd, hgram⟩ := orthogonal_branch_final_gram n T E F hfull hp
  exact ⟨PhysicalFlowClosure.dagger_gadget_mem _, unary_inverse_of_gram_inverse _ hd hgram⟩

end AmplitudeNorm.CoherentControl
