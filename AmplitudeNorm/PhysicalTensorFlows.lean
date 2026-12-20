import AmplitudeNorm.PhysicalWireRelabeling

namespace AmplitudeNorm.PhysicalTensorFlows
open PhysicalFlowClosure PhysicalWireRelabeling CircuitUnitarity CircuitTensor GadgetTensor
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Projective scalars remain external to the physical gadget. -/
theorem smul_mem_closure {G : Library} {n : ℕ} (c : ℂ) (hc : c ≠ 0)
    {M : QMatrix n} (hM : M ∈ physicalClosure G n) : c • M ∈ physicalClosure G n := by
  have h := image_closure_subset_closure_image (continuous_const_smul c)
    (Set.mem_image_of_mem (fun A : QMatrix n => c • A) hM)
  apply (closure_mono ?_) h
  rintro N ⟨M,⟨T,z,hz,rfl⟩,rfl⟩
  exact ⟨T,c*z,mul_ne_zero hc hz,(smul_smul c z T.matrix).symm⟩

/-- Adjoint completion makes forward projective closure stable under adjoints;
this does not manufacture exact forward adjoint circuits. -/
theorem adjoint_mem_closure {G : Library} {n : ℕ} {M : QMatrix n}
    (hM : M ∈ physicalClosure G n) : M.conjTranspose ∈ physicalClosure G n := by
  have hc : Continuous (Matrix.conjTranspose : QMatrix n → QMatrix n) := by fun_prop
  have h := image_closure_subset_closure_image hc (Set.mem_image_of_mem Matrix.conjTranspose hM)
  apply (closure_minimal ?_ isClosed_closure) h
  rintro N ⟨M,⟨T,c,hc,rfl⟩,rfl⟩
  have hT : T.matrix.conjTranspose ∈ physicalClosure G n := by
    simpa only [DaggerLibrary.daggerGadget_matrix,DaggerLibrary.embedGadget_matrix] using
      dagger_gadget_mem (DaggerLibrary.daggerGadget (DaggerLibrary.embedGadget T))
  rw [Matrix.conjTranspose_smul]
  exact smul_mem_closure (star c) (star_ne_zero.mpr hc) hT

/-- The real physical Lie algebra is adjoint-stable, by actual closure semantics. -/
theorem adjoint_generator {G : Library} {n : ℕ} {X : QMatrix n}
    (hX : X ∈ physicalLie G n) : X.conjTranspose ∈ physicalLie G n := by
  intro t
  have he : (t • X).conjTranspose = t • X.conjTranspose := by
    ext y x
    simp [Matrix.conjTranspose_apply,Complex.real_smul]
  rw [← he,Matrix.exp_conjTranspose]
  exact adjoint_mem_closure (hX t)

/-- Tensoring with an identity is precisely the actual bypass placement. -/
theorem lift_left_tensor {m n : ℕ} (X : QMatrix m) :
    liftMatrix (left m n) X = matrixTensor X (1 : QMatrix n) := by
  classical
  ext y x
  simp only [liftMatrix,outside_left,matrixTensor,Matrix.one_apply]
  split_ifs <;> simp

theorem tensor_identity_generator {G : Library} {m n : ℕ} {X : QMatrix m}
    (hX : X ∈ physicalLie G m) : matrixTensor X (1 : QMatrix n) ∈ physicalLie G (m+n) := by
  rw [← lift_left_tensor]
  exact lift_generator (left m n) hX

end AmplitudeNorm.PhysicalTensorFlows
