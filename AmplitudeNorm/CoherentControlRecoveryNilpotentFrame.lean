import AmplitudeNorm.CoherentControlRecoverySpectralBlocks
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Mathematical unitary coordinates for a nonzero square-zero unary.
The unitary is never declared physically available. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentControl CoherentControlResumeConditional
open scoped ComplexOrder

theorem square_zero_unitary_frame (A : Matrix Bool Bool ℂ) (hA : A ≠ 0)
    (hAA : A*A = 0) :
    ∃ V : Matrix Bool Bool ℂ, V*V.conjTranspose = 1 ∧
      (V*A*V.conjTranspose) false false = 0 ∧
      (V*A*V.conjTranspose) true false = 0 ∧
      (V*A*V.conjTranspose) true true = 0 := by
  let H := A*A.conjTranspose
  have hh : H.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian
  let W := hh.eigenvectorUnitary
  have hw : (W : Matrix Bool Bool ℂ)*(W : Matrix Bool Bool ℂ).conjTranspose = 1 := Unitary.coe_mul_star_self W
  have hw' : (W : Matrix Bool Bool ℂ).conjTranspose*W = 1 := Unitary.coe_star_mul_self W
  let d : Bool → ℂ := fun b => (hh.eigenvalues b : ℂ)
  have he : (W : Matrix Bool Bool ℂ).conjTranspose*H*W = Matrix.diagonal d := by
    simpa only [Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose,
      Function.comp_def,d,W,RCLike.ofReal_eq_complex_ofReal] using
      hh.conjStarAlgAut_star_eigenvectorUnitary
  have hH : H ≠ 0 := by
    intro hz
    have ha : A.conjTranspose = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp
      (show A.conjTranspose.conjTranspose*A.conjTranspose = 0 by simpa only [Matrix.conjTranspose_conjTranspose] using hz)
    exact hA (by simpa only [Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero]
      using congrArg Matrix.conjTranspose ha)
  obtain ⟨b,hb⟩ : ∃ b, d b ≠ 0 := by
    by_contra hn
    push Not at hn
    have hd : Matrix.diagonal d = 0 := by ext x y; simp [Matrix.diagonal_apply,hn]
    have hz := congrArg (fun M : Matrix Bool Bool ℂ => (W : Matrix Bool Bool ℂ)*M*(W : Matrix Bool Bool ℂ).conjTranspose) he
    rw [hd,Matrix.mul_zero,Matrix.zero_mul] at hz
    simp only [← Matrix.mul_assoc,hw,Matrix.one_mul] at hz
    have hh0 : H = 0 := by simpa only [Matrix.mul_assoc,hw,Matrix.mul_one] using hz
    exact hH hh0
  let M := (W : Matrix Bool Bool ℂ).conjTranspose*A*W
  have hMD : M * Matrix.diagonal d = 0 := by
    rw [← he]
    dsimp only [M]
    calc
      _ = (W : Matrix Bool Bool ℂ).conjTranspose * (A * ((W : Matrix Bool Bool ℂ)*(W : Matrix Bool Bool ℂ).conjTranspose) * H) * W := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by
        rw [hw,Matrix.mul_one]
        dsimp only [H]
        rw [← Matrix.mul_assoc A A,hAA,Matrix.zero_mul,Matrix.mul_zero,Matrix.zero_mul]
  have hcol (a : Bool) : M a b = 0 := by
    have hc := congrArg (fun N : Matrix Bool Bool ℂ => N a b) hMD
    simp only [Matrix.mul_diagonal,Matrix.zero_apply] at hc
    exact (mul_eq_zero.mp hc).resolve_right hb
  have hMM : M*M = 0 := by
    dsimp only [M]
    calc
      _ = (W : Matrix Bool Bool ℂ).conjTranspose * (A * ((W : Matrix Bool Bool ℂ)*(W : Matrix Bool Bool ℂ).conjTranspose) * A) * W := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hw,Matrix.mul_one,hAA,Matrix.mul_zero,Matrix.zero_mul]
  have ht : M.trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent
    (show IsNilpotent M from ⟨2,by simpa only [pow_two] using hMM⟩)).eq_zero
  have ht' : M false false + M true true = 0 := by
    simpa only [Matrix.trace,Matrix.diag_apply,Fintype.sum_bool,add_comm] using ht
  let e : Equiv.Perm Bool := Equiv.swap false b
  let V := (W : Matrix Bool Bool ℂ).conjTranspose.submatrix e (Equiv.refl Bool)
  have hV : V*V.conjTranspose = 1 := by
    simp only [V,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_conjTranspose]
    change (W : Matrix Bool Bool ℂ).conjTranspose.submatrix e (Equiv.refl Bool) *
      (W : Matrix Bool Bool ℂ).submatrix (Equiv.refl Bool) e = 1
    rw [Matrix.submatrix_mul_equiv,hw']
    simp
  have hc : V*A*V.conjTranspose = M.submatrix e e := by
    simp only [V,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_conjTranspose]
    change (W : Matrix Bool Bool ℂ).conjTranspose.submatrix e (Equiv.refl Bool) * A *
      (W : Matrix Bool Bool ℂ).submatrix (Equiv.refl Bool) e = _
    have hAe : A = A.submatrix (Equiv.refl Bool) (Equiv.refl Bool) := rfl
    conv_lhs => rw [hAe]
    rw [Matrix.submatrix_mul_equiv]
    exact Matrix.submatrix_mul_equiv _ _ e (Equiv.refl Bool) e
  refine ⟨V,hV,?_,?_,?_⟩
  all_goals rw [hc]; simp only [Matrix.submatrix_apply]
  · simpa only [e,Equiv.swap_apply_left] using hcol b
  · simpa only [e,Equiv.swap_apply_left] using hcol (e true)
  · cases b <;> simp [e,hcol] at ht' ⊢ <;> exact ht'

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Nilpotent transition image supplies a mathematical output frame with all
three vanishing coefficients required by the spectral-block theorem. -/
theorem transition_nilpotent_canonical_frame (U : BipartiteMatrix α)
    (hline : (∀ B : Matrix α α ℂ, transitionFamily U B = 0) ∨
      ∃ A : Matrix Bool Bool ℂ, A ≠ 0 ∧ A*A = 0 ∧
        ∀ B : Matrix α α ℂ, ∃ c : ℂ, transitionFamily U B = c • A) :
    ∃ V : Matrix Bool Bool ℂ, V*V.conjTranspose = 1 ∧
      (∀ B : Matrix α α ℂ, transitionFamily (localOutput V*U) B false false = 0) ∧
      (∀ B : Matrix α α ℂ, transitionFamily (localOutput V*U) B true false = 0) ∧
      (∀ B : Matrix α α ℂ, transitionFamily (localOutput V*U) B true true = 0) := by
  rcases hline with hz | ⟨A,hA,hAA,hline⟩
  · refine ⟨1,by simp,?_,?_,?_⟩ <;> intro B <;>
      simp only [localOutput_one,Matrix.one_mul,hz B,Matrix.zero_apply]
  · obtain ⟨V,hV,h00,h10,h11⟩ := square_zero_unitary_frame A hA hAA
    have hc (B : Matrix α α ℂ) : ∃ c : ℂ,
        transitionFamily (localOutput V*U) B = c • (V*A*V.conjTranspose) := by
      obtain ⟨c,hc⟩ := hline B
      exact ⟨c,by rw [transitionFamily_output_covariance,hc,Matrix.mul_smul,Matrix.smul_mul]⟩
    refine ⟨V,hV,?_,?_,?_⟩
    all_goals intro B; obtain ⟨c,hc⟩ := hc B; rw [hc]
    · simp only [Matrix.smul_apply,smul_eq_mul,h00,mul_zero]
    · simp only [Matrix.smul_apply,smul_eq_mul,h10,mul_zero]
    · simp only [Matrix.smul_apply,smul_eq_mul,h11,mul_zero]

theorem local_conjugate_kronecker (V X : Matrix Bool Bool ℂ) (B : Matrix α α ℂ) :
    localOutput V.conjTranspose * Matrix.kronecker X B * localOutput V =
      Matrix.kronecker (V.conjTranspose*X*V) B := by
  unfold localOutput Matrix.kronecker
  rw [← Matrix.mul_kronecker_mul V.conjTranspose X (1 : Matrix α α ℂ) B]
  rw [← Matrix.mul_kronecker_mul (V.conjTranspose*X) V ((1 : Matrix α α ℂ)*B) 1]
  simp only [Matrix.one_mul,Matrix.mul_one]

/-- The positive conditional action in original output coordinates. The
unitary V is an output coordinate certificate, never a physical gate premise. -/
theorem nilpotent_transition_positive_action (U : BipartiteMatrix α)
    (hU : U*U.conjTranspose = 1)
    (hline : (∀ B : Matrix α α ℂ, transitionFamily U B = 0) ∨
      ∃ A : Matrix Bool Bool ℂ, A ≠ 0 ∧ A*A = 0 ∧
        ∀ B : Matrix α α ℂ, ∃ c : ℂ, transitionFamily U B = c • A) :
    ∃ V : Matrix Bool Bool ℂ, ∃ C P : Matrix α α ℂ,
      V*V.conjTranspose = 1 ∧
      U*computationalZ*U.conjTranspose = Matrix.kronecker (1 : Matrix Bool Bool ℂ) C +
        Matrix.kronecker (V.conjTranspose*outputZ*V) P ∧
      C.IsHermitian ∧ IsStarProjection P ∧ P.PosSemidef ∧
      C*P = 0 ∧ P*C = 0 ∧ C*C = 1-P := by
  obtain ⟨V,hV,h00,h10,h11⟩ := transition_nilpotent_canonical_frame U hline
  have hV' : V.conjTranspose*V = 1 := mul_eq_one_comm.mp hV
  have hlocal : localOutput (α := α) V.conjTranspose * localOutput V = 1 := by
    rw [localOutput_mul,hV',localOutput_one]
  obtain ⟨C,P,he,hh⟩ := canonical_transition_positive_action (localOutput V*U)
    (localOutput_mul_unitary V U hV hU) h00 h11 h10
  have he' := congrArg (fun M : BipartiteMatrix α => localOutput V.conjTranspose*M*localOutput V) he
  have hl : localOutput V.conjTranspose *
      ((localOutput V*U)*computationalZ*(localOutput V*U).conjTranspose) * localOutput V =
      U*computationalZ*U.conjTranspose := by
    simp only [Matrix.conjTranspose_mul,localOutput_adjoint]
    calc
      _ = (localOutput V.conjTranspose*localOutput V) * U * computationalZ * U.conjTranspose *
          (localOutput V.conjTranspose*localOutput V) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hlocal,Matrix.one_mul,Matrix.mul_one]
  rw [hl,Matrix.mul_add,Matrix.add_mul,local_conjugate_kronecker,
    local_conjugate_kronecker,Matrix.mul_one,hV'] at he'
  exact ⟨V,C,P,hV,he',hh⟩

/-- Original filter/coherence hypotheses and the finite-Q case now imply
positive conditional action, including derived positivity and orthogonality. -/
theorem coherent_finiteQ_positive_action {G : Library} {n : ℕ}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (hf : (orthogonalRaySet G).Finite)
    (U : QMatrix (n+1)) (hU : U*U.conjTranspose = 1)
    (hu : U ∈ rectangularClosure G (n+1) (n+1)) :
    ∃ V : Matrix Bool Bool ℂ, ∃ C P : Matrix (Bits n) (Bits n) ℂ,
      V*V.conjTranspose = 1 ∧
      (lastWireMatrix U)*computationalZ*(lastWireMatrix U).conjTranspose =
        Matrix.kronecker (1 : Matrix Bool Bool ℂ) C +
        Matrix.kronecker (V.conjTranspose*outputZ*V) P ∧
      C.IsHermitian ∧ IsStarProjection P ∧ P.PosSemidef ∧
      C*P = 0 ∧ P*C = 0 ∧ C*C = 1-P :=
  nilpotent_transition_positive_action (lastWireMatrix U) (lastWireMatrix_unitary U hU)
    (coherent_finiteQ_transition_nilpotent_line hfilter hcoh hf U hU hu)

end AmplitudeNorm.CoherentControlRecovery
