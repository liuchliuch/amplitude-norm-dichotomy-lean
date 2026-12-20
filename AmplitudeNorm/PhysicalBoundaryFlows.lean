import AmplitudeNorm.JointWeightProjection

namespace AmplitudeNorm.PhysicalBoundaryFlows
open PhysicalFlowClosure CircuitUnitarity
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable local instance (n : ℕ) : NormedAlgebra ℝ (QMatrix n) where
  norm_smul_le := by
    intro r M
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simpa using norm_smul_le (r : ℂ) M

/-- Computational restriction fixes the same complementary string on both sides. -/
noncomputable def pinMatrix {m n : ℕ} (p : Fin m ↪ Fin n) (base : Bits n)
    (M : QMatrix n) : QMatrix m := fun y x => M (fillPorts p base y) (fillPorts p base x)

noncomputable def pinSquare {G : Library} {m n : ℕ} (T : Gadget G n n)
    (p : Fin m ↪ Fin n) (base : Bits n) : Gadget G m m where
  width := T.width
  circuit := T.circuit
  inputPorts := p.trans T.inputPorts
  outputPorts := p.trans T.outputPorts
  initialBits := fillPorts T.inputPorts T.initialBits base
  finalBits := fillPorts T.outputPorts T.finalBits base

theorem pinSquare_matrix {G : Library} {m n : ℕ} (T : Gadget G n n)
    (p : Fin m ↪ Fin n) (base : Bits n) : (pinSquare T p base).matrix = pinMatrix p base T.matrix := by
  ext y x
  unfold pinSquare Gadget.matrix pinMatrix
  rw [GadgetComposition.fill_nested,GadgetComposition.fill_nested]

theorem pinMatrix_one {m n : ℕ} (p : Fin m ↪ Fin n) (base : Bits n) :
    pinMatrix p base 1 = 1 := by
  classical
  have hinj : Function.Injective (fillPorts p base) := by
    intro x y h
    funext i
    simpa only [fillPorts_on_port] using congrFun h (p i)
  ext y x
  simp only [pinMatrix,Matrix.one_apply,hinj.eq_iff]

theorem continuous_pinMatrix {m n : ℕ} (p : Fin m ↪ Fin n) (base : Bits n) :
    Continuous (pinMatrix p base : QMatrix n → QMatrix m) := by
  apply continuous_pi
  intro y
  apply continuous_pi
  intro x
  exact (continuous_apply _).comp (continuous_apply _)

/-- Arbitrary boundary restriction is physical and therefore preserves closure. -/
theorem pin_mem_closure {G : Library} {m n : ℕ} (p : Fin m ↪ Fin n) (base : Bits n)
    {M : QMatrix n} (hM : M ∈ physicalClosure G n) : pinMatrix p base M ∈ physicalClosure G m := by
  have h := image_closure_subset_closure_image (continuous_pinMatrix p base)
    (Set.mem_image_of_mem (pinMatrix p base) hM)
  apply (closure_mono ?_) h
  rintro N ⟨M,⟨T,z,hz,rfl⟩,rfl⟩
  refine ⟨pinSquare T p base,z,hz,?_⟩
  rw [pinSquare_matrix]
  rfl

theorem exp_square_zero {n : ℕ} (X : QMatrix n) (hX : X*X=0) :
    NormedSpace.exp X = 1+X := by
  have hsq : X^2=0 := by simpa only [pow_two] using hX
  rw [NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro k hk
    have hle : 2 ≤ k := by simpa only [Finset.mem_range,not_lt] using hk
    rw [pow_eq_zero_of_le hle hsq,smul_zero]

theorem exp_smul_square_zero {n : ℕ} (X : QMatrix n) (hX : X*X=0) (t : ℝ) :
    NormedSpace.exp (t • X) = 1+t • X := by
  apply exp_square_zero
  simp [smul_mul_assoc,mul_smul_comm,hX]

/-- Pinning a nilpotent flow is justified by exact exponential identities, not by
assuming that arbitrary matrix compression commutes with exponentiation. -/
theorem pin_nilpotent_generator {G : Library} {m n : ℕ} (p : Fin m ↪ Fin n) (base : Bits n)
    {X : QMatrix n} (hX : X ∈ physicalLie G n) (hsq : X*X=0)
    (hpin : pinMatrix p base X * pinMatrix p base X = 0) :
    pinMatrix p base X ∈ physicalLie G m := by
  intro t
  rw [exp_smul_square_zero _ hpin]
  have h := pin_mem_closure p base (hX t)
  rw [exp_smul_square_zero _ hsq] at h
  have he : pinMatrix p base (1+t • X) = 1+t • pinMatrix p base X := by
    change pinMatrix p base 1 + t • pinMatrix p base X = _
    rw [pinMatrix_one]
  rwa [he] at h

/-- An active joint weight makes its matrix square exactly zero. -/
theorem jointPart_square_zero {n : ℕ} (p : Fin n → Option Bool) (X : QMatrix n)
    (j : Fin n) (v : Bool) (hp : p j = some v) :
    JointWeightProjection.jointPart Finset.univ p X *
      JointWeightProjection.jointPart Finset.univ p X = 0 := by
  classical
  ext y x
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z hz
  by_cases he : z j = v
  · have hb : ¬ (y j = v ∧ z j = !v) := by
      intro h
      cases v <;> simp_all
    rw [JointWeightProjection.jointPart_active_zero p X j v hp y z hb,zero_mul]
  · have hb : ¬ (z j = v ∧ x j = !v) := fun h => he h.1
    rw [JointWeightProjection.jointPart_active_zero p X j v hp z x hb,mul_zero]

end AmplitudeNorm.PhysicalBoundaryFlows
