import AmplitudeNorm.FullSixWireControlRecoveryCompiler

/-! A real actual source, obtained from reversible-core classification, supplies
its own real full-rank cap. Native gates need not share a real frame. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.FullSixWireControlRecovery
open FullSixWireControlResume FullSixWireControl ActualSectorCompilerSource
open FramedSectorControl PhysicalRestrictionClosure CircuitTensor PhysicalBoundaryFlows
open scoped MatrixGroups

def sixCapPolynomial {𝕜 : Type*} [Ring 𝕜] (M : Matrix (Bits 6) (Bits 6) 𝕜) : 𝕜 :=
  M ![false,false,false,false,false,false] ![false,false,false,false,false,false] *
    M ![false,false,false,false,false,false] ![true,true,false,false,false,false] -
  M ![false,false,false,false,false,false] ![false,true,false,false,false,false] *
    M ![false,false,false,false,false,false] ![true,false,false,false,false,false]

theorem sixCapPolynomial_smul {𝕜 : Type*} [CommRing 𝕜] (c : 𝕜)
    (M : Matrix (Bits 6) (Bits 6) 𝕜) : sixCapPolynomial (c • M) = c^2 * sixCapPolynomial M := by
  simp only [sixCapPolynomial,Matrix.smul_apply,smul_eq_mul]
  ring

theorem real_source_nonzero_cap (A : Submonoid (Matrix (Bits 6) (Bits 6) ℂ))
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Bits 6) ℝ, Q.toPGL ∈ closure
      (Matrix.ProjGenLinGroup.mk '' (RealProjectiveSource.realUnits A : Set (GL (Bits 6) ℝ)))) :
    ∃ R ∈ RealProjectiveSource.realUnits A, sixCapPolynomial (R : Matrix (Bits 6) (Bits 6) ℝ) ≠ 0 := by
  classical
  let y : Bits 6 := ![false,false,false,false,false,false]
  let x : Bits 6 := ![true,true,false,false,false,false]
  let Q := Matrix.SpecialLinearGroup.transvection (show y ≠ x by decide) (1 : ℝ)
  have hQ : sixCapPolynomial (Q : Matrix (Bits 6) (Bits 6) ℝ) = 1 := by
    norm_num [Q,y,x,Matrix.SpecialLinearGroup.transvection_coe,sixCapPolynomial,
      Matrix.add_apply,Matrix.one_apply,Matrix.single_apply,funext_iff,Fin.forall_fin_succ]
  have hc := ProjectiveClosure.matrix_closure_scalar_saturation
    (RealProjectiveSource.realUnits A : Set (GL (Bits 6) ℝ)) (Matrix.SpecialLinearGroup.toGL Q) (hdense Q)
  by_contra hn
  have hz : ∀ R ∈ RealProjectiveSource.realUnits A,
      sixCapPolynomial (R : Matrix (Bits 6) (Bits 6) ℝ) = 0 := by simpa using hn
  have hclosed : IsClosed {M : Matrix (Bits 6) (Bits 6) ℝ | sixCapPolynomial M = 0} :=
    isClosed_eq (by unfold sixCapPolynomial; fun_prop) continuous_const
  have hs : {B : Matrix (Bits 6) (Bits 6) ℝ | ∃ R ∈ RealProjectiveSource.realUnits A,
      ∃ c : ℝ, c ≠ 0 ∧ c • (R : Matrix (Bits 6) (Bits 6) ℝ) = B} ⊆
        {M | sixCapPolynomial M = 0} := by
    rintro _ ⟨R,hR,c,hc,rfl⟩
    simp only [Set.mem_setOf_eq,sixCapPolynomial_smul,hz R hR,mul_zero]
  have hf := closure_minimal hs hclosed hc
  change sixCapPolynomial (Q : Matrix (Bits 6) (Bits 6) ℝ) = 0 at hf
  rw [hQ] at hf
  exact one_ne_zero hf

def capFromSix {G : Library} (T : Gadget G 6 6) : Gadget G 2 0 :=
  (pinSquare T (left 2 4) (join ![false,false] ![false,false,false,false])).pinOutput ![false,false]

theorem capFromSix_apply {G : Library} (T : Gadget G 6 6) (a b : Bool) :
    capCoefficient (capFromSix T) a b =
      T.matrix ![false,false,false,false,false,false] ![a,b,false,false,false,false] := by
  unfold capCoefficient
  rw [capFromSix,Gadget.pinOutput_matrix,pinSquare_matrix]
  simp only [pinMatrix,GadgetComposition.fill_left]
  congr 1 <;> funext i <;> fin_cases i <;> rfl

theorem capFromSix_det {G : Library} (T : Gadget G 6 6) :
    (capMatrix (capFromSix T)).det = sixCapPolynomial T.matrix := by
  rw [cap_det]
  simp only [capFromSix_apply,sixCapPolynomial]

def fullActualSource (D : DiagonalUnaryFrame) (G : Library) :=
  coordinateSource (fullBitsEquiv 6).symm
    (framedSectorMatrices G (fullSector 6) (sectorFrameUnit D (fullSector 6)))

theorem fullActualSource_witness (D : DiagonalUnaryFrame) {G : Library}
    {M : QMatrix 6} (hM : M ∈ fullActualSource D G) :
    ∃ T : Gadget G 6 6, M = D.conjugate T.matrix := by
  obtain ⟨B,hB,rfl⟩ := hM
  obtain ⟨T,hT,rfl⟩ := framedSector_witness (fullSector 6) (sectorFrameUnit D (fullSector 6)) hB
  refine ⟨T,?_⟩
  ext y x
  simp [coordinateMap_apply,frameMap,sectorFrameUnit,Matrix.diagonal_mul,Matrix.mul_diagonal,
    restrict,DiagonalUnaryFrame.conjugate,fullBitsEquiv]

def capFrameFactor (D : DiagonalUnaryFrame) : ℂ :=
  star (D.tensorEntry ![false,false,false,false,false,false]) * D.entry false ^ 4

theorem framed_cap_entry (D : DiagonalUnaryFrame) {G : Library} (T : Gadget G 6 6) (a b : Bool) :
    D.conjugate T.matrix ![false,false,false,false,false,false] ![a,b,false,false,false,false] =
      capFrameFactor D * (D.entry a * D.entry b * capCoefficient (capFromSix T) a b) := by
  rw [capFromSix_apply]
  simp only [DiagonalUnaryFrame.conjugate,DiagonalUnaryFrame.tensorEntry,Fin.prod_univ_succ,
    Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ]
  unfold capFrameFactor
  simp only [DiagonalUnaryFrame.tensorEntry,Fin.prod_univ_succ,
    Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ]
  ring

theorem exists_real_cap_from_source (D : DiagonalUnaryFrame)
    (hD : ∀ b, IsAlgebraic ℚ (D.entry b)) {G : Library}
    (hdense : ∀ Q : Matrix.SpecialLinearGroup (Bits 6) ℝ, Q.toPGL ∈ closure
      (Matrix.ProjGenLinGroup.mk '' (RealProjectiveSource.realUnits (fullActualSource D G) : Set (GL (Bits 6) ℝ)))) :
    ∃ β : Gadget G 2 0, (capMatrix β).det ≠ 0 ∧
      ∃ ν : ℂ, ν ≠ 0 ∧ IsAlgebraic ℚ ν ∧ ∀ a b,
        (ν * (D.entry a * D.entry b * capCoefficient β a b)).im = 0 := by
  obtain ⟨R,hR,hr⟩ := real_source_nonzero_cap (fullActualSource D G) hdense
  obtain ⟨M,hM,z,hz,hza,he⟩ := hR
  change z • M = (R.val).map Complex.ofReal at he
  obtain ⟨T,rfl⟩ := fullActualSource_witness D hM
  have hp : sixCapPolynomial (z • D.conjugate T.matrix) ≠ 0 := by
    rw [he]
    have hh : sixCapPolynomial (R.val.map Complex.ofReal) = ((sixCapPolynomial R.val : ℝ) : ℂ) := by
      simp [sixCapPolynomial,Matrix.map_apply]
    rw [hh]
    exact_mod_cast hr
  have hformula : sixCapPolynomial (D.conjugate T.matrix) =
      (capFrameFactor D)^2 * (D.entry false)^2 * (D.entry true)^2 * (capMatrix (capFromSix T)).det := by
    simp only [sixCapPolynomial,framed_cap_entry,cap_det]
    ring
  have hβ : (capMatrix (capFromSix T)).det ≠ 0 := by
    intro hh
    apply hp
    rw [sixCapPolynomial_smul,hformula,hh]
    ring
  have hq : capFrameFactor D ≠ 0 :=
    mul_ne_zero (star_ne_zero.mpr (D.tensorEntry_ne_zero _)) (pow_ne_zero _ (entry_ne_zero D false))
  have hqa : IsAlgebraic ℚ (capFrameFactor D) := by
    apply IsAlgebraic.mul
    · exact (CliffordAlgebraic.algebraic_prod _ _ (fun i hi => hD _)).algHom
        (Complex.conjAe.restrictScalars ℚ).toAlgHom
    · exact (hD false).pow 4
  refine ⟨capFromSix T,hβ,z * capFrameFactor D,mul_ne_zero hz hq,hza.mul hqa,?_⟩
  intro a b
  have hh := congrArg (fun N : QMatrix 6 =>
    N ![false,false,false,false,false,false] ![a,b,false,false,false,false]) he
  change z * D.conjugate T.matrix _ _ = (_ : ℝ) at hh
  rw [framed_cap_entry] at hh
  have hi := congrArg Complex.im hh
  simpa only [← mul_assoc,Complex.ofReal_im] using hi

end AmplitudeNorm.FullSixWireControlRecovery
