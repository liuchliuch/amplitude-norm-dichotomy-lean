import AmplitudeNorm.CompactRecoveryFrameStates
import AmplitudeNorm.ProductPreserverBasics

/-! Transfer the compact Pauli-coordinate classification back to the
original library and its original common-diagonal-Clifford-frame predicate. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer
variable {n : ℕ}

theorem productPreserving_mul (A B : QMatrix n) (hA : IsProductPreserving A)
    (hB : IsProductPreserving B) : IsProductPreserving (A*B) := by
  intro v hv hn
  rw [← Matrix.mulVec_mulVec]
  exact ProductPreserverBasics.preserves_all_product_vectors A hA _ (hB v hv hn)

theorem frame_matrix_product (D : DiagonalUnaryFrame) : IsProductPreserving (D.tensorMatrix n) := by
  intro v hv hn
  obtain ⟨c,f,hf⟩ := hv
  refine ⟨c,fun i b => D.entry b * f i b,?_⟩
  intro x
  simp only [DiagonalUnaryFrame.tensorMatrix, Matrix.mulVec_diagonal, Pi.mul_apply,
    DiagonalUnaryFrame.tensorEntry, hf, Finset.prod_mul_distrib]
  ring

theorem frame_adjoint_product (D : DiagonalUnaryFrame) :
    IsProductPreserving (D.tensorMatrix n).conjTranspose := by
  intro v hv hn
  obtain ⟨c,f,hf⟩ := hv
  refine ⟨c,fun i b => star (D.entry b) * f i b,?_⟩
  intro x
  simp only [DiagonalUnaryFrame.tensorMatrix, Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal,
    Pi.mul_apply, Pi.star_apply, DiagonalUnaryFrame.tensorEntry, star_prod, hf, Finset.prod_mul_distrib]
  ring

theorem productPreserving_conjugate_iff (D : DiagonalUnaryFrame) (A : QMatrix n) :
    IsProductPreserving (D.conjugate A) ↔ IsProductPreserving A := by
  have he : D.tensorMatrix n * D.conjugate A * (D.tensorMatrix n).conjTranspose = A := by
    rw [D.conjugate_eq]
    calc
      _ = (D.tensorMatrix n * (D.tensorMatrix n).conjTranspose) * A *
          (D.tensorMatrix n * (D.tensorMatrix n).conjTranspose) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [D.tensorMatrix_right_unitary, Matrix.one_mul, Matrix.mul_one]
  constructor
  · intro h
    rw [← he]
    exact productPreserving_mul _ _ (productPreserving_mul _ _ (frame_matrix_product D) h)
      (frame_adjoint_product D)
  · intro h
    rw [D.conjugate_eq]
    exact productPreserving_mul _ _ (productPreserving_mul _ _ (frame_adjoint_product D) h)
      (frame_matrix_product D)

/-- Original no-filter and semantic unary coordinate facts now imply the
original easy predicate. No physical realization of D is required. -/
theorem easy_of_framed_unary_axes {G : Library} (hG : ¬ G.HasUnaryFilter)
    (D : AlgebraicDiagonalFrame) (haxes : FramedUnaryPauliAxes G D.frame)
    (R : Gadget (DaggerLibrary.library G) 0 1) (z : ℂ) (hz : z ≠ 0)
    (hR : ∀ b : Bits 1, frameVector D.frame (fun x => R.matrix x Fin.elim0) b = z) : G.IsEasy := by
  classical
  by_cases hp : ∀ g, IsProductPreserving (G.matrix g)
  · exact Or.inr (Or.inl hp)
  · push Not at hp
    obtain ⟨g,hg⟩ := hp
    obtain ⟨S,w,hw,hS⟩ := frameLibrary_plus_ray D R z hz hR
    have hg' : ¬ IsProductPreserving ((frameLibrary G D).matrix g) := by
      intro h
      exact hg ((productPreserving_conjugate_iff D.frame _).mp h)
    have hc := native_clifford_of_unary_axes (frameLibrary_no_filter hG D)
      (frameLibrary_unary_axes D haxes) S w hw hS g hg'
    exact Or.inr (Or.inr ⟨D.frame,hc⟩)

end AmplitudeNorm.CompactRecovery
