import AmplitudeNorm.CompactUnaryRays

/-! Invertible actual unaries act bijectively on preparable rays, using their
actual adjoint as projective inverse. The ray set need not be finite. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem scalarUnitary_right_gram {n : ℕ} (T : QMatrix n) (hT : IsScalarUnitary T) :
    ∃ c : ℝ, 0 < c ∧ T.conjTranspose * T = (c : ℂ) • 1 ∧
      T * T.conjTranspose = (c : ℂ) • 1 := by
  obtain ⟨c, hc, he⟩ := hT
  have hcn : (c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hc)
  have hi : ((c : ℂ)⁻¹ • T.conjTranspose) * T = 1 := by
    rw [Matrix.smul_mul, he, smul_smul, inv_mul_cancel₀ hcn, one_smul]
  have hj := mul_eq_one_comm.mp hi
  refine ⟨c, hc, he, ?_⟩
  have hk := congrArg (fun M : QMatrix n => (c : ℂ) • M) hj
  simpa only [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hcn, one_smul] using hk

/-- The matrix representative may differ by a nonzero global scalar from an
actual preparation. This does not add scalar multiplication to physical syntax. -/
def PreparableRay (G : Library) (v : Matrix (Bits 1) (Bits 0) ℂ) : Prop :=
  ∃ S : Gadget G 0 1, ∃ c : ℂ, c ≠ 0 ∧ v = c • S.matrix

theorem actual_preparable {G : Library} (S : Gadget G 0 1) : PreparableRay G S.matrix :=
  ⟨S, 1, one_ne_zero, by simp⟩

theorem preparable_smul {G : Library} {v : Matrix (Bits 1) (Bits 0) ℂ}
    (hv : PreparableRay G v) (c : ℂ) (hc : c ≠ 0) : PreparableRay G (c • v) := by
  obtain ⟨S, d, hd, rfl⟩ := hv
  exact ⟨S, c*d, mul_ne_zero hc hd, by rw [smul_smul]⟩

theorem preparable_mul {G : Library} (T : Gadget G 1 1)
    {v : Matrix (Bits 1) (Bits 0) ℂ} (hv : PreparableRay G v) :
    PreparableRay G (T.matrix * v) := by
  obtain ⟨S, c, hc, rfl⟩ := hv
  refine ⟨GadgetComposition.compose S T, c, hc, ?_⟩
  rw [GadgetComposition.compose_matrix, Matrix.mul_smul]

/-- Every actual invertible Γ unary preserves and reflects preparability of
rays. This is the permutation assertion without any finite-set premise. -/
theorem preparable_mul_iff {G : Library} (hG : ¬ G.HasUnaryFilter)
    (T : Gadget (DaggerLibrary.library G) 1 1) (hd : T.matrix.det ≠ 0)
    (v : Matrix (Bits 1) (Bits 0) ℂ) :
    PreparableRay (DaggerLibrary.library G) (T.matrix * v) ↔
      PreparableRay (DaggerLibrary.library G) v := by
  constructor
  · intro h
    obtain ⟨c, hc, he⟩ := dagger_scalarUnitary hG T hd
    have hcn : (c : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hc)
    have hp := preparable_mul (DaggerLibrary.daggerGadget T) h
    rw [DaggerLibrary.daggerGadget_matrix, ← Matrix.mul_assoc, he,
      Matrix.smul_mul, Matrix.one_mul] at hp
    have hq := preparable_smul hp (c : ℂ)⁻¹ (inv_ne_zero hcn)
    simpa only [smul_smul, inv_mul_cancel₀ hcn, one_smul] using hq
  · exact preparable_mul T

/-- The explicit round trip through an actual unary and its actual adjoint
recovers each state up to a single positive global scalar. -/
theorem actual_round_trip {G : Library} (hG : ¬ G.HasUnaryFilter)
    (T : Gadget (DaggerLibrary.library G) 1 1) (hd : T.matrix.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : Gadget (DaggerLibrary.library G) 0 1,
      (GadgetComposition.compose (GadgetComposition.compose S T)
        (DaggerLibrary.daggerGadget T)).matrix = (c : ℂ) • S.matrix := by
  obtain ⟨c, hc, he⟩ := dagger_scalarUnitary hG T hd
  refine ⟨c, hc, fun S => ?_⟩
  rw [GadgetComposition.compose_matrix, GadgetComposition.compose_matrix,
    DaggerLibrary.daggerGadget_matrix, ← Matrix.mul_assoc, he,
    Matrix.smul_mul, Matrix.one_mul]

end AmplitudeNorm.CompactUnary
