import AmplitudeNorm.CoherentRealFrameRecoveryClosed
import AmplitudeNorm.ProductTensorPolynomials
import AmplitudeNorm.PolynomialGrid

/-! Nonzero native output coefficients are genuinely generic on real product
inputs. One-variable perturbation removes every exceptional zero coefficient. -/
noncomputable section
namespace AmplitudeNorm.CoherentRealFrameRecovery
set_option maxHeartbeats 1600000
open MultiaffineFactors
open Matrix MvPolynomial StateTensorPolynomial ProductTensorPolynomials
open scoped BigOperators Topology

/-- An invertible matrix has a real affine product input with no zero output
coefficients. Infinite real grids determine the complex coefficient polynomial. -/
theorem exists_full_support_real_product {n : ℕ} (U : QMatrix n)
    (hU : U*U.conjTranspose=1) :
    ∃ f : Fin n → Bool → ℝ, ∀ y, U.mulVec (fun x => ∏ i, (f i (x i) : ℂ)) y ≠ 0 := by
  classical
  let P : Bits n → MvPolynomial (Fin n) ℂ := fun y => tensorPolynomial (U y)
  have hP (y) : P y ≠ 0 := by
    intro hz
    have hr (x) : U y x=0 := by
      have he := congrArg (fun p : MvPolynomial (Fin n) ℂ => p.coeff (booleanExponent x)) hz
      simpa [P,coeff_tensorPolynomial] using he
    have he := congrArg (fun M : QMatrix n => M y y) hU
    simp [Matrix.mul_apply,hr] at he
  have hp : (∏ y, P y) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun y _ => hP y)
  obtain ⟨x,hx,he⟩ := PolynomialGrid.exists_nonzero_on_infinite_affine_grid
    (∏ y, P y) hp (fun _ => Set.range (Complex.ofReal : ℝ → ℂ))
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  choose r hr using hx
  refine ⟨fun i b => if b then r i else 1, ?_⟩
  intro y
  have hy : MvPolynomial.eval x (P y) ≠ 0 := by
    rw [map_prod] at he
    exact (Finset.prod_ne_zero_iff.mp he) y (Finset.mem_univ y)
  simpa [P,eval_tensorPolynomial,Matrix.mulVec,dotProduct,← hr,apply_ite,Complex.ofReal_one] using hy

/-- Interpolating product factors gives literal univariate coefficient
polynomials. A full-support endpoint ensures only finitely many bad parameters. -/
theorem full_support_outside_finite {n : ℕ} (U : QMatrix n)
    (f g : Fin n → Bool → ℝ)
    (hg : ∀ y, U.mulVec (fun x => ∏ i, (g i (x i) : ℂ)) y ≠ 0) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ t ∉ E, ∀ y,
      U.mulVec (fun x => ∏ i, ((f i (x i)+t*(g i (x i)-f i (x i)) : ℝ) : ℂ)) y ≠ 0 := by
  classical
  let p : Bits n → Polynomial ℂ := fun y =>
    ∑ x, Polynomial.C (U y x) * ∏ i,
      (Polynomial.C (f i (x i) : ℂ)+Polynomial.X*Polynomial.C ((g i (x i)-f i (x i) : ℝ) : ℂ))
  have he (y) (t : ℝ) : (p y).eval (t : ℂ)=
      U.mulVec (fun x => ∏ i, ((f i (x i)+t*(g i (x i)-f i (x i)) : ℝ) : ℂ)) y := by
    simp only [p,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_X,Complex.ofReal_add,
      Complex.ofReal_mul,Complex.ofReal_sub,Matrix.mulVec,dotProduct]
  have hp (y) : p y ≠ 0 := by
    intro hz
    have hh := he y 1
    simp [hz] at hh
    exact hg y hh.symm
  let E : Set ℝ := ⋃ y, {t | (p y).eval (t : ℂ)=0}
  have hE : E.Finite := by
    apply Set.finite_iUnion
    intro y
    have hroot := Polynomial.finite_setOfPred_isRoot (hp y)
    exact hroot.preimage (fun x _ y _ h => Complex.ofReal_injective h)
  refine ⟨E,hE,?_⟩
  intro t ht y hz
  apply ht
  apply Set.mem_iUnion.mpr
  refine ⟨y,?_⟩
  exact (he y t).trans hz

/-- Full-support unary-slice reality suffices on all real product inputs.
Polynomial perturbation and closedness remove zero-coordinate exceptions. -/
theorem projectively_real_of_full_support_slices {n : ℕ} (U : QMatrix n)
    (hU : U*U.conjTranspose=1)
    (hs : ∀ f : Fin n → Bool → ℝ,
      (∀ y, U.mulVec (fun x => ∏ i, (f i (x i) : ℂ)) y ≠ 0) →
      ∀ x (i : Fin n), ∃ c : ℂ, c ≠ 0 ∧ ∀ b : Bool,
        (c*U.mulVec (fun y => ∏ j, (f j (y j) : ℂ)) (Function.update x i b)).im=0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, (c*U i j).im=0 := by
  apply projectively_real_of_real_product_images U hU
  intro v hv
  obtain ⟨f,hf⟩ := hv
  obtain ⟨g,hg⟩ := exists_full_support_real_product U hU
  obtain ⟨E,hE,hgood⟩ := full_support_outside_finite U f g hg
  let F : ℝ → Bits n → ℂ := fun t =>
    U.mulVec (fun x => ∏ i, ((f i (x i)+t*(g i (x i)-f i (x i)) : ℝ) : ℂ))
  have hd : Dense (Set.univ \ E) := dense_univ.sdiff_finite hE
  have hall : ∀ t, ProjectivelyRealVector (F t) := by
    apply real_images_of_dense F (by unfold F Matrix.mulVec dotProduct; fun_prop) hd
    intro t ht
    apply projectively_real_of_unary_slices _ (hgood t ht.2)
    exact hs (fun i b => f i b+t*(g i b-f i b)) (hgood t ht.2)
  have he := hall 0
  have hv' : v=fun x => ∏ i, (f i (x i) : ℂ) := funext hf
  rw [hv']
  change ProjectivelyRealVector _
  simpa only [F,zero_mul,add_zero] using he

end AmplitudeNorm.CoherentRealFrameRecovery
