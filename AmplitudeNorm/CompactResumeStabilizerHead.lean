import AmplitudeNorm.CompactResumeStabilizerLift

/-! Literal first-bit Paulis and the lifted logical generators for the
stabilizer-superposition lemma. -/
noncomputable section
namespace AmplitudeNorm.CompactStabilizer
open PauliCentralizer PauliAlgebra CliffordStabilizers
open CircuitUnitarity CliffordPlacement PauliPlacementRestriction
variable {n : ℕ}

def headMask (n : ℕ) : Bits (n+1) := fun i => decide (i=0)
def headX (n : ℕ) : QMatrix (n+1) := X (headMask n)
def headZ (n : ℕ) : QMatrix (n+1) := Z (headMask n)

theorem outside_headMask (n : ℕ) :
    outsideBits (tailPorts n) (headMask n) = headMask n := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [outsideBits, tailPorts, headMask]
  · simp [outsideBits, tailPorts, headMask]

theorem headX_commute (M : QMatrix n) :
    headX n * liftMatrix (tailPorts n) M = liftMatrix (tailPorts n) M * headX n := by
  have h := outside_X_commute (tailPorts n) (headMask n) M
  simpa only [outside_headMask, headX] using h

theorem headZ_commute (M : QMatrix n) :
    headZ n * liftMatrix (tailPorts n) M = liftMatrix (tailPorts n) M * headZ n := by
  have h := outside_Z_commute (tailPorts n) (headMask n) M
  simpa only [outside_headMask, headZ] using h

theorem X_mulVec (a : Bits n) (v : Bits n → ℂ) (x : Bits n) :
    (X a).mulVec v x = v (xorBits a x) := by
  classical
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (xorBits a x)]
  · simp
  · intro y hy hne
    have he : x ≠ xorBits a y := by
      intro he
      have h := congrArg (xorBits a) he
      simp only [xorBits_self] at h
      exact hne h.symm
    simp [he]
  · simp

theorem Z_mulVec (a : Bits n) (v : Bits n → ℂ) (x : Bits n) :
    (Z a).mulVec v x = sign a x * v x := by
  classical
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · simp
  · intro y hy hne; simp [Ne.symm hne]
  · simp

theorem xor_head_cons (b : Bool) (x : Bits n) :
    xorBits (headMask n) (Fin.cons b x) = Fin.cons (!b) x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [xorBits, headMask]

theorem headX_joinState (a b : Bits n → ℂ) :
    (headX n).mulVec (joinState a b) = joinState b a := by
  funext x
  rw [← Fin.cons_self_tail x]
  change (X (headMask n)).mulVec _ _ = _
  rw [X_mulVec, xor_head_cons]
  cases hx : x 0 <;> simp [joinState_cons]

theorem headZ_joinState (a b : Bits n → ℂ) :
    (headZ n).mulVec (joinState a b) = joinState a (-b) := by
  funext x
  rw [← Fin.cons_self_tail x]
  change (Z (headMask n)).mulVec _ _ = _
  rw [Z_mulVec]
  have he : sign (headMask n) (Fin.cons (x 0) (Fin.tail x)) = if x 0 then -1 else 1 :=
    sign_single 0 _
  rw [he]
  cases hx : x 0 <;> simp [joinState_cons]

def logicalZ (P : QMatrix n) : QMatrix (n+1) := headZ n * liftMatrix (tailPorts n) P
def logicalX (Q : QMatrix n) : QMatrix (n+1) := headX n * liftMatrix (tailPorts n) Q

theorem logicalZ_pauli {P : QMatrix n} (hP : IsPauli P) : IsPauli (logicalZ P) :=
  mul_isPauli (Z_isPauli _) (lift_isPauli _ hP)

theorem logicalX_pauli {Q : QMatrix n} (hQ : IsPauli Q) : IsPauli (logicalX Q) :=
  mul_isPauli (X_isPauli _) (lift_isPauli _ hQ)

theorem logicalZ_hermitian {P : QMatrix n} (hP : P.conjTranspose = P) :
    (logicalZ P).conjTranspose = logicalZ P := by
  rw [logicalZ, Matrix.conjTranspose_mul, ← lift_star, hP]
  change _ * (Z (headMask n)).conjTranspose = _
  rw [Z_star]
  exact (headZ_commute P).symm

theorem logicalX_hermitian {Q : QMatrix n} (hQ : Q.conjTranspose = Q) :
    (logicalX Q).conjTranspose = logicalX Q := by
  rw [logicalX, Matrix.conjTranspose_mul, ← lift_star, hQ]
  change _ * (X (headMask n)).conjTranspose = _
  rw [X_star]
  exact (headX_commute Q).symm

theorem logicalZ_joinState (P : QMatrix n) (a b : Bits n → ℂ) :
    (logicalZ P).mulVec (joinState a b) = joinState (P.mulVec a) (-P.mulVec b) := by
  rw [logicalZ, ← Matrix.mulVec_mulVec, lift_joinState, headZ_joinState]

theorem logicalX_joinState (Q : QMatrix n) (a b : Bits n → ℂ) :
    (logicalX Q).mulVec (joinState a b) = joinState (Q.mulVec b) (Q.mulVec a) := by
  rw [logicalX, ← Matrix.mulVec_mulVec, lift_joinState, headX_joinState]

theorem headZX_anticommute (n : ℕ) : headZ n * headX n = -(headX n * headZ n) := by
  rw [headZ, headX, ZX_commute]
  have he : sign (headMask n) (headMask n) = -1 := by
    change sign (fun j => decide (j=0)) (headMask n) = -1
    rw [sign_single]; simp [headMask]
  rw [he, neg_one_smul]

theorem logicalZX_commute {P Q : QMatrix n} (h : P*Q = -(Q*P)) :
    logicalZ P * logicalX Q = logicalX Q * logicalZ P := by
  have hpq : liftMatrix (tailPorts n) P * liftMatrix (tailPorts n) Q =
      -(liftMatrix (tailPorts n) Q * liftMatrix (tailPorts n) P) := by
    rw [← lift_mul, h, ← neg_one_smul ℂ (Q*P), lift_smul, neg_one_smul, lift_mul]
  unfold logicalZ logicalX
  calc
    _ = (headZ n * headX n) * (liftMatrix (tailPorts n) P * liftMatrix (tailPorts n) Q) := by
      rw [Matrix.mul_assoc (headZ n), ← Matrix.mul_assoc (liftMatrix (tailPorts n) P),
        ← headX_commute P]
      simp only [Matrix.mul_assoc]
    _ = (headX n * headZ n) * (liftMatrix (tailPorts n) Q * liftMatrix (tailPorts n) P) := by
      rw [headZX_anticommute, hpq, neg_mul_neg]
    _ = _ := by
      rw [Matrix.mul_assoc (headX n), ← Matrix.mul_assoc (headZ n), headZ_commute Q]
      simp only [Matrix.mul_assoc]

theorem logicalZ_commute_lift {P R : QMatrix n} (h : P*R = R*P) :
    logicalZ P * liftMatrix (tailPorts n) R = liftMatrix (tailPorts n) R * logicalZ P := by
  unfold logicalZ
  rw [Matrix.mul_assoc, ← lift_mul, h, lift_mul, ← Matrix.mul_assoc, headZ_commute R]
  exact Matrix.mul_assoc _ _ _

theorem logicalX_commute_lift {Q R : QMatrix n} (h : Q*R = R*Q) :
    logicalX Q * liftMatrix (tailPorts n) R = liftMatrix (tailPorts n) R * logicalX Q := by
  unfold logicalX
  rw [Matrix.mul_assoc, ← lift_mul, h, lift_mul, ← Matrix.mul_assoc, headX_commute R]
  exact Matrix.mul_assoc _ _ _

end AmplitudeNorm.CompactStabilizer
