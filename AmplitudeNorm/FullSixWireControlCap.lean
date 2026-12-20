import AmplitudeNorm.FullSixWireControl

/-! Full-rank two-bit effects are extracted from an open condition on actual
forward approximants. No exact zero pattern is inferred from density. -/
noncomputable section
namespace AmplitudeNorm.FullSixWireControl
open ThreeWireControlExtension PhysicalFlowClosure PhysicalBoundaryFlows
open FramedPhysicalPairing CircuitTensor
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Reshape a literal two-qubit cap as its Schmidt coefficient matrix. -/
def capMatrix {G : Library} (β : Gadget G 2 0) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => β.matrix Fin.elim0 ![decide (i=1),decide (j=1)]

def capPolynomial (M : QMatrix 3) : ℂ :=
  M ![false,false,false] ![false,false,false] * M ![false,false,false] ![true,true,false] -
    M ![false,false,false] ![false,true,false] * M ![false,false,false] ![true,false,false]

theorem capPolynomial_smul (c : ℂ) (M : QMatrix 3) : capPolynomial (c • M) = c^2*capPolynomial M := by
  simp only [capPolynomial,Matrix.smul_apply,smul_eq_mul]
  ring

theorem capPolynomial_transvection (c : ℂ) :
    capPolynomial (1+Matrix.single ![false,false,false] ![true,true,false] c) = c := by
  norm_num [capPolynomial,Matrix.add_apply,Matrix.one_apply,Matrix.single_apply,
    funext_iff,Fin.forall_fin_succ]

/-- Nonvanishing of the Schmidt determinant passes to some actual approximant,
not to every approximant and not as an equality constraint. -/
theorem actual_nonzero_capPolynomial {G : Library} {M : QMatrix 3}
    (hM : M ∈ physicalClosure G 3) (hdet : capPolynomial M ≠ 0) :
    ∃ T : Gadget G 3 3, capPolynomial T.matrix ≠ 0 := by
  classical
  by_contra hn
  have hzero : ∀ T : Gadget G 3 3, capPolynomial T.matrix = 0 := by
    simpa only [not_exists,not_not] using hn
  have hc : IsClosed {A : QMatrix 3 | capPolynomial A=0} :=
    isClosed_eq (by unfold capPolynomial; fun_prop) continuous_const
  have hactual : (actual G 3 : Set (QMatrix 3)) ⊆ {A | capPolynomial A=0} := by
    rintro A ⟨T,c,hc,rfl⟩
    simp only [Set.mem_setOf_eq,capPolynomial_smul,hzero T,mul_zero]
  exact hdet (closure_minimal hactual hc hM)

def capFromThree {G : Library} (T : Gadget G 3 3) : Gadget G 2 0 :=
  (pinSquare T (left 2 1) (join ![false,false] ![false])).pinOutput ![false,false]

theorem capFromThree_apply {G : Library} (T : Gadget G 3 3) (a b : Bool) :
    (capFromThree T).matrix Fin.elim0 ![a,b] = T.matrix ![false,false,false] ![a,b,false] := by
  rw [capFromThree,Gadget.pinOutput_matrix,pinSquare_matrix]
  simp only [pinMatrix,GadgetComposition.fill_left]
  congr 1 <;> funext i <;> fin_cases i <;> rfl

theorem capFromThree_det {G : Library} (T : Gadget G 3 3) :
    (capMatrix (capFromThree T)).det = capPolynomial T.matrix := by
  rw [Matrix.det_fin_two]
  simp only [capMatrix,show (decide ((0 : Fin 2)=1))=false from rfl,
    show (decide ((1 : Fin 2)=1))=true from rfl,capFromThree_apply,capPolynomial]
  rfl

/-- Undoing one common diagonal frame is merely a matrix identity, never a
physical frame gate. -/
theorem preimage_single (D : DiagonalUnaryFrame) {n : ℕ} (y x : Bits n) (Y : QMatrix n)
    (hY : D.conjugate Y = Matrix.single y x (1 : ℂ)) :
    Y = (D.tensorEntry y * star (D.tensorEntry x)) • Matrix.single y x (1 : ℂ) := by
  ext u v
  rw [D.entry_of_conjugate Y u v,hY]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.single_apply]
  by_cases hy : y=u <;> by_cases hx : x=v <;> simp_all

/-- Actual full-Schmidt-rank two-qubit cap from real full three-wire control
in a common frame. The cap has arbitrary algebraic entries, not presumed odd. -/
theorem exists_full_rank_cap (D : DiagonalUnaryFrame) {G : Library}
    (h3 : RealControl (framedLie D G 3)) :
    ∃ β : Gadget G 2 0, (capMatrix β).det ≠ 0 := by
  let y : Bits 3 := ![false,false,false]
  let x : Bits 3 := ![true,true,false]
  have hyx : y ≠ x := by decide
  have hE : Matrix.single y x (1 : ℂ) ∈ framedLie D G 3 := h3 _
    (by simp [Matrix.trace,Matrix.diag,Matrix.single_apply,hyx,hyx.symm])
    (by intro u v; simp only [Matrix.single_apply]; split_ifs <;> simp)
  obtain ⟨Y,hY,hDY⟩ := hE
  let c : ℂ := D.tensorEntry y * star (D.tensorEntry x)
  have hc : c ≠ 0 := mul_ne_zero (D.tensorEntry_ne_zero _) (star_ne_zero.mpr (D.tensorEntry_ne_zero _))
  have hflow := hY (1 : ℝ)
  rw [one_smul,preimage_single D y x Y hDY,Matrix.smul_single,smul_eq_mul,mul_one,
    SpecialLinearGeneration.exp_single hyx] at hflow
  obtain ⟨T,hT⟩ := actual_nonzero_capPolynomial hflow (by simpa only [y,x,capPolynomial_transvection] using hc)
  exact ⟨capFromThree T,by rwa [capFromThree_det]⟩

end AmplitudeNorm.FullSixWireControl
