import AmplitudeNorm.RealProjectiveSource
import AmplitudeNorm.ActualSectorCompilerSource

namespace AmplitudeNorm.LocalRealSourceDensity
open Matrix RealProjectiveSource ActualSectorCompilerSource
open scoped Matrix.Norms.L2Operator MatrixGroups
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Localized physical approximation survives fixed-pivot real normalization.
The resulting source keeps its actual witness and algebraic scalar. -/
theorem pivot_mem_closure (A : Submonoid (Matrix ι ι ℂ))
    (hA : ∀ M ∈ A, ∀ i j, IsAlgebraic ℚ (M i j))
    (V : Set (Matrix ι ι ℂ)) (hV : IsOpen V)
    (hreal : ∀ M ∈ V, M ∈ scalarSaturation (A : Set (Matrix ι ι ℂ)) →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, (c*M i j).im = 0)
    {M : Matrix ι ι ℂ} (hMV : M ∈ V)
    (hM : M ∈ closure (scalarSaturation (A : Set (Matrix ι ι ℂ))))
    {a b : ι} (hab : M a b ≠ 0) :
    pivotMatrix a b M ∈ closure (realSource A : Set (Matrix ι ι ℝ)) := by
  let W := V ∩ {N : Matrix ι ι ℂ | N a b ≠ 0}
  have hW : IsOpen W := hV.inter (isOpen_ne.preimage
    ((continuous_apply b).comp (continuous_apply a)))
  have hloc : M ∈ closure (W ∩ scalarSaturation (A : Set (Matrix ι ι ℂ))) :=
    hW.inter_closure ⟨⟨hMV,hab⟩,hM⟩
  have himg := mem_closure_image (continuousAt_pivotMatrix hab) hloc
  apply closure_mono ?_ himg
  rintro R ⟨N,⟨⟨hNV,hNp⟩,hNs⟩,rfl⟩
  obtain ⟨c,hc,hr⟩ := hreal N hNV hNs
  obtain ⟨B,hB,z,hz,hN⟩ := hNs
  have hBp : B a b ≠ 0 := by
    intro hb
    apply hNp
    simp [hN,Matrix.smul_apply,hb]
  have hBr : ∃ d : ℂ, d ≠ 0 ∧ ∀ i j, (d*B i j).im = 0 := by
    refine ⟨c*z,mul_ne_zero hc hz,?_⟩
    intro i j
    simpa [hN,Matrix.smul_apply,smul_eq_mul,mul_assoc] using hr i j
  rw [hN,pivotMatrix_smul a b z hz B]
  exact pivotMatrix_mem A hA hB hBp hBr

theorem projective_mem_of_pivot (A : Submonoid (Matrix ι ι ℂ))
    (Q : GL ι ℝ) (a : ι) (ha : (Q : Matrix ι ι ℝ) a a ≠ 0)
    (hp : pivotMatrix a a ((Q : Matrix ι ι ℝ).map Complex.ofReal) ∈
      closure (realSource A : Set (Matrix ι ι ℝ))) :
    ProjGenLinGroup.mk Q ∈ closure (ProjGenLinGroup.mk '' (realUnits A : Set (GL ι ℝ))) := by
  let U : GL ι ℝ := Q * GeneralLinearGroup.scalar ι (Units.mk0 ((Q : Matrix ι ι ℝ) a a) ha)⁻¹
  have hu : (U : Matrix ι ι ℝ) = pivotMatrix a a ((Q : Matrix ι ι ℝ).map Complex.ofReal) := by
    ext i j
    simp only [U,Units.val_mul,GeneralLinearGroup.coe_scalar,Units.val_inv_eq_inv_val,
      Units.val_mk0,Matrix.scalar_apply,Matrix.mul_diagonal,pivotMatrix,Matrix.map_apply,
      Matrix.smul_apply,smul_eq_mul]
    simp [mul_comm]
  have hU : U ∈ closure (realUnits A : Set (GL ι ℝ)) := by
    have hv : (U : Matrix ι ι ℝ) ∈ closure (realSource A : Set (Matrix ι ι ℝ)) := by
      simpa only [hu] using hp
    exact Units.isOpenMap_val.preimage_closure_subset_closure_preimage hv
  have him := image_closure_subset_closure_image
    (show Continuous (ProjGenLinGroup.mk : GL ι ℝ → PGL(ι,ℝ)) from QuotientGroup.continuous_mk)
    (Set.mem_image_of_mem _ hU)
  simpa [U] using him

/-- Actual real projective source density near any nonzero pivot, obtained from
complex physical approximation rather than assumed as a compiler interface. -/
theorem local_projective_density (A : Submonoid (Matrix ι ι ℂ))
    (hA : ∀ M ∈ A, ∀ i j, IsAlgebraic ℚ (M i j))
    (V : Set (Matrix ι ι ℂ)) (hV : IsOpen V)
    (hreal : ∀ M ∈ V, M ∈ scalarSaturation (A : Set (Matrix ι ι ℂ)) →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, (c*M i j).im = 0)
    (Q : GL ι ℝ) (hQV : (Q : Matrix ι ι ℝ).map Complex.ofReal ∈ V)
    (hQ : (Q : Matrix ι ι ℝ).map Complex.ofReal ∈
      closure (scalarSaturation (A : Set (Matrix ι ι ℂ))))
    (a : ι) (ha : (Q : Matrix ι ι ℝ) a a ≠ 0) :
    ProjGenLinGroup.mk Q ∈ closure (ProjGenLinGroup.mk '' (realUnits A : Set (GL ι ℝ))) := by
  apply projective_mem_of_pivot A Q a ha
  apply pivot_mem_closure A hA V hV hreal hQV hQ
  simpa using ha

end AmplitudeNorm.LocalRealSourceDensity
