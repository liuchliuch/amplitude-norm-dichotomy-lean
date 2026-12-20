import AmplitudeNorm.ThreeWireControlRecoveryPinning
import AmplitudeNorm.ThreeWireControlExtensionComplex

/-! From an actual two-wire XX direction and unary controls to matrix units.
This is the downstream generation step, independent of the entangler witness. -/
noncomputable section
namespace AmplitudeNorm.ThreeWireControlRecovery
open ConditionalHopping ThreeWireControlExtensionMasks ThreeWireControlExtension
open CircuitUnitarity PhysicalFlowClosure
attribute [local instance 100] LieRing.ofAssociativeRing

def pairZX : QMatrix 2 := productMatrix ![z, localX]
def pairJLeft : QMatrix 2 := productMatrix ![lower - raise, 1]
def pairJRight : QMatrix 2 := productMatrix ![1, lower - raise]

theorem pairJLeft_bracket : ⁅pairJLeft, pairXX⁆ = (2 : ℝ) • pairZX := by
  change productMatrix _ * productMatrix _ - productMatrix _ * productMatrix _ = _
  rw [productMatrix_mul, productMatrix_mul]
  ext y x
  simp only [pairZX, productMatrix, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
  cases h0 : y 0 <;> cases h1 : x 0 <;> cases h2 : y 1 <;> cases h3 : x 1 <;>
    norm_num [localX, lower, raise, z, Matrix.mul_apply, Matrix.single_apply,
      Matrix.diagonal_apply, Matrix.one_apply, h0, h1, h2, h3]

theorem pairJRight_bracket : ⁅pairJRight, pairZX⁆ = (2 : ℝ) • zz (0 : Fin 2) 1 := by
  change productMatrix _ * productMatrix _ - productMatrix _ * productMatrix _ = _
  rw [productMatrix_mul, productMatrix_mul]
  ext y x
  simp only [zz, productMatrix, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
  cases h0 : y 0 <;> cases h1 : x 0 <;> cases h2 : y 1 <;> cases h3 : x 1 <;>
    norm_num [zzFactors, localX, lower, raise, z, Matrix.mul_apply, Matrix.single_apply,
      Matrix.diagonal_apply, Matrix.one_apply, h0, h1, h2, h3]

theorem pairJLeft_eq : pairJLeft = maskedFlip (0 : Fin 2) ∅ false - maskedFlip 0 ∅ true := by
  ext y x
  simp only [pairJLeft, maskedFlip, productMatrix, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Matrix.sub_apply]
  cases h0 : y 0 <;> cases h1 : x 0 <;> cases h2 : y 1 <;> cases h3 : x 1 <;>
    norm_num [flipFactors, transition, lower, raise, Matrix.single_apply,
      Matrix.one_apply, h0, h1, h2, h3]

theorem pairJRight_eq : pairJRight = maskedFlip (1 : Fin 2) ∅ false - maskedFlip 1 ∅ true := by
  ext y x
  simp only [pairJRight, maskedFlip, productMatrix, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Matrix.sub_apply]
  cases h0 : y 0 <;> cases h1 : x 0 <;> cases h2 : y 1 <;> cases h3 : x 1 <;>
    norm_num [flipFactors, transition, lower, raise, Matrix.single_apply,
      Matrix.one_apply, h0, h1, h2, h3]

/-- Two local real brackets rotate XX into ZZ, inside the same real Lie algebra. -/
theorem pairZZ_mem (L : LieSubalgebra ℝ (QMatrix 2))
    (hflip : ∀ a v, maskedFlip a ∅ v ∈ L) (hXX : pairXX ∈ L) : zz (0 : Fin 2) 1 ∈ L := by
  have hleft : pairJLeft ∈ L := pairJLeft_eq.symm ▸ L.sub_mem (hflip 0 false) (hflip 0 true)
  have hright : pairJRight ∈ L := pairJRight_eq.symm ▸ L.sub_mem (hflip 1 false) (hflip 1 true)
  have hz := L.lie_mem hleft hXX
  rw [pairJLeft_bracket] at hz
  have hZX : pairZX ∈ L := by
    simpa only [smul_smul, show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul] using L.smul_mem (1/2 : ℝ) hz
  have hzz := L.lie_mem hright hZX
  rw [pairJRight_bracket] at hzz
  simpa only [smul_smul, show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul] using L.smul_mem (1/2 : ℝ) hzz

/-- Ordered placement of two different wires, at any larger arity. -/
def pairPorts {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Fin 2 ↪ Fin n where
  toFun := ![a,b]
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- Pairwise XX plus unary controls generate all off-diagonal matrix units.
This works at three wires in particular and does not presuppose three-wire control. -/
theorem units_of_pairXX {n : ℕ} (L2 : LieSubalgebra ℝ (QMatrix 2))
    (Ln : LieSubalgebra ℝ (QMatrix n))
    (hflip2 : ∀ a v, maskedFlip a ∅ v ∈ L2)
    (hflipn : ∀ a v, maskedFlip a ∅ v ∈ Ln)
    (hXX : pairXX ∈ L2)
    (hlift : ∀ (p : Fin 2 ↪ Fin n) (M : QMatrix 2), M ∈ L2 → liftMatrix p M ∈ Ln)
    (y x : Bits n) (hyx : y ≠ x) : Matrix.single y x (1 : ℂ) ∈ Ln := by
  apply all_units Ln hflipn
  · intro a b hab
    have h := hlift (pairPorts a b hab) _ (pairZZ_mem L2 hflip2 hXX)
    rw [lift_zz] at h
    exact h
  · exact hyx

/-- Real-valued off-diagonal entries can be scaled inside a real Lie algebra. -/
theorem real_single_mem {n : ℕ} (L : LieSubalgebra ℝ (QMatrix n))
    (hunit : ∀ y x, y ≠ x → Matrix.single y x (1 : ℂ) ∈ L)
    (y x : Bits n) (hyx : y ≠ x) (c : ℂ) (hc : c.im = 0) : Matrix.single y x c ∈ L := by
  have he : (c.re : ℂ) = c := by
    apply Complex.ext <;> simp [hc]
  simpa [Matrix.smul_single, Complex.real_smul, he] using L.smul_mem c.re (hunit y x hyx)

/-- Real matrix units imply full real traceless control in complex coordinates. -/
theorem realControl_of_units {n : ℕ} (L : LieSubalgebra ℝ (QMatrix n))
    (hunit : ∀ y x, y ≠ x → Matrix.single y x (1 : ℂ) ∈ L) : RealControl L := by
  intro M htrace hreal
  let a : Bits n := fun _ => false
  have hdiff : ∀ i (c : ℂ), c.im = 0 → Matrix.single i i c - Matrix.single a a c ∈ L := by
    intro i c hc
    by_cases hi : i = a
    · subst i; simp
    have h := L.lie_mem (hunit i a hi) (hunit a i (Ne.symm hi))
    rw [MatrixUnitControl.bracket_single_reverse] at h
    have he : (c.re : ℂ) = c := by apply Complex.ext <;> simp [hc]
    simpa [smul_sub, Matrix.smul_single, Complex.real_smul, he] using L.smul_mem c.re h
  have hd : Matrix.diagonal (Matrix.diag M) ∈ L := by
    have hs : (∑ i, (Matrix.single i i (M i i) - Matrix.single a a (M i i))) ∈ L :=
      L.sum_mem (fun i _ => hdiff i (M i i) (hreal i i))
    have heq : (∑ i, Matrix.single a a (M i i)) = 0 := by
      calc
        _ = Matrix.single a a (∑ i, M i i) := by
          exact (map_sum (Matrix.singleLinearMap ℂ a a) (fun i => M i i) Finset.univ).symm
        _ = 0 := by
          change Matrix.single a a (Matrix.trace M) = 0
          simp [htrace]
    change Matrix.diagonal (fun i => M i i) ∈ L
    simpa [Finset.sum_sub_distrib, Matrix.sum_single_eq_diagonal, heq, Matrix.diag_apply] using hs
  have ho : M - Matrix.diagonal (Matrix.diag M) ∈ L := by
    rw [Matrix.matrix_eq_sum_single (M - Matrix.diagonal (Matrix.diag M))]
    apply L.sum_mem
    intro i hi
    apply L.sum_mem
    intro j hj
    by_cases hij : i = j
    · subst j; simp
    · simp only [Matrix.sub_apply, Matrix.diagonal, Matrix.of_apply, if_neg hij, sub_zero]
      exact real_single_mem L hunit i j hij (M i j) (hreal i j)
  simpa using L.add_mem ho hd

/-- Full three-wire real control from the genuine two-wire XX flow and local
transitions. The missing entangler-to-XX step is not assumed to be solved here. -/
theorem physical_real_three_of_XX {G : Library}
    (hflip2 : ∀ a v, maskedFlip a ∅ v ∈ physicalLie G 2)
    (hflip3 : ∀ a v, maskedFlip a ∅ v ∈ physicalLie G 3)
    (hXX : pairXX ∈ physicalLie G 2) : RealControl (physicalLie G 3) :=
  realControl_of_units _ (units_of_pairXX _ _ hflip2 hflip3 hXX
    (fun p M hM => lift_generator (k := 1) p hM))

def unaryPort {n : ℕ} (a : Fin n) : Fin 1 ↪ Fin n where
  toFun := fun _ => a
  inj' := fun _ _ _ => Subsingleton.elim _ _

theorem unary_flip_trace (v : Bool) : Matrix.trace (maskedFlip (0 : Fin 1) ∅ v) = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  change (∏ i, flipFactors (0 : Fin 1) ∅ v i (x i) (x i)) = 0
  apply Finset.prod_eq_zero (i := 0) (Finset.mem_univ _)
  cases v <;> cases h : x 0 <;> simp [flipFactors, transition, h, Matrix.single_apply]

theorem unary_flip_real (v : Bool) (y x : Bits 1) :
    (maskedFlip (0 : Fin 1) ∅ v y x).im = 0 := by
  simp only [maskedFlip, productMatrix, Fin.prod_univ_succ, Fin.prod_univ_zero]
  cases v <;> cases h0 : y 0 <;> cases h1 : x 0 <;>
    simp [flipFactors, transition, Matrix.single_apply, h0, h1]

/-- Unary real special-linear Lie control supplies every placed transition. -/
theorem flips_of_unary {n : ℕ} (L1 : LieSubalgebra ℝ (QMatrix 1))
    (Ln : LieSubalgebra ℝ (QMatrix n)) (h1 : RealControl L1)
    (hlift : ∀ (p : Fin 1 ↪ Fin n) (M : QMatrix 1), M ∈ L1 → liftMatrix p M ∈ Ln)
    (a : Fin n) (v : Bool) : maskedFlip a ∅ v ∈ Ln := by
  have h := hlift (unaryPort a) _ (h1 _ (unary_flip_trace v) (unary_flip_real v))
  rw [lift_flip] at h
  exact h

/-- The downstream promotion theorem has only unary control, one two-wire XX
direction, and legitimate placement maps. No three-wire control is assumed. -/
theorem real_three_of_unary_XX
    (L1 : LieSubalgebra ℝ (QMatrix 1)) (L2 : LieSubalgebra ℝ (QMatrix 2))
    (L3 : LieSubalgebra ℝ (QMatrix 3)) (h1 : RealControl L1)
    (hXX : pairXX ∈ L2)
    (hlift12 : ∀ (p : Fin 1 ↪ Fin 2) (M : QMatrix 1), M ∈ L1 → liftMatrix p M ∈ L2)
    (hlift13 : ∀ (p : Fin 1 ↪ Fin 3) (M : QMatrix 1), M ∈ L1 → liftMatrix p M ∈ L3)
    (hlift23 : ∀ (p : Fin 2 ↪ Fin 3) (M : QMatrix 2), M ∈ L2 → liftMatrix p M ∈ L3) :
    RealControl L3 :=
  realControl_of_units _ (units_of_pairXX _ _ (flips_of_unary L1 L2 h1 hlift12)
    (flips_of_unary L1 L3 h1 hlift13) hXX hlift23)

theorem physical_real_three_of_unary_XX {G : Library}
    (h1 : RealControl (physicalLie G 1)) (hXX : pairXX ∈ physicalLie G 2) :
    RealControl (physicalLie G 3) :=
  real_three_of_unary_XX _ _ _ h1 hXX
    (fun p _ h => lift_generator (k := 1) p h)
    (fun p _ h => lift_generator (k := 2) p h)
    (fun p _ h => lift_generator (k := 1) p h)

/-- A single common diagonal frame is retained at all arities. Availability of
XX in this frame remains an explicit physical premise at this endpoint. -/
theorem framed_real_three_of_unary_XX (D : DiagonalUnaryFrame) {G : Library}
    (h1 : RealControl (FramedPhysicalPairing.framedLie D G 1))
    (hXX : pairXX ∈ FramedPhysicalPairing.framedLie D G 2) :
    RealControl (FramedPhysicalPairing.framedLie D G 3) :=
  real_three_of_unary_XX _ _ _ h1 hXX
    (fun p _ h => framed_lift D (k := 1) p h)
    (fun p _ h => framed_lift D (k := 2) p h)
    (fun p _ h => framed_lift D (k := 1) p h)

end AmplitudeNorm.ThreeWireControlRecovery
