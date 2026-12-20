import AmplitudeNorm.PolynomialGrid
import AmplitudeNorm.ProjectivePolynomialTransport
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Product grids of projective rays
This proves the finite and infinite product-ray-grid lemma for actual
multihomogeneous polynomials in independent pairs of coordinates. Representatives
are arbitrary nonzero vectors, and distinctness is their nonzero determinant.
The proof includes the point at infinity, local homogeneous scaling, coefficient
recovery, tensorization of recovery maps, and exact polynomial reconstruction.
-/
namespace AmplitudeNorm.ProjectiveGrid

open Classical

variable {K : Type*} [Field K]

/-- Literal nonzero representatives of projective rays. -/
def NonzeroRay (v : K × K) : Prop := v.1 ≠ 0 ∨ v.2 ≠ 0

/-- Distinct projective rays, expressed without selecting a chart. -/
def DistinctRays (v w : K × K) : Prop := v.1 * w.2 ≠ w.1 * v.2

noncomputable def chart (v : K × K) : Option K :=
  if v.1 = 0 then none else some (v.2 / v.1)

noncomputable def rayScale (v : K × K) : K := if v.1 = 0 then v.2 else v.1

def binaryEval (d : ℕ) (c : Fin (d + 1) → K) (v : K × K) : K :=
  ∑ k, c k * v.1 ^ (d - k.val) * v.2 ^ k.val

theorem rayScale_ne_zero (v : K × K) (hv : NonzeroRay v) : rayScale v ≠ 0 := by
  classical
  unfold rayScale
  split_ifs with h
  · exact hv.resolve_left (not_not.mpr h)
  · exact h

theorem chart_ne_of_distinct (v w : K × K) (h : DistinctRays v w) :
    chart v ≠ chart w := by
  classical
  by_cases hv : v.1 = 0 <;> by_cases hw : w.1 = 0
  · exact False.elim (h (by simp [hv, hw]))
  · simp [chart, hv, hw]
  · simp [chart, hv, hw]
  · intro he
    have he' : v.2 / v.1 = w.2 / w.1 := by simpa [chart, hv, hw] using he
    apply h
    have := (div_eq_div_iff hv hw).mp he'
    simpa [mul_comm] using this.symm

theorem binaryEval_chart (d : ℕ) (c : Fin (d + 1) → K) (v : K × K) :
    binaryEval d c v = rayScale v ^ d *
      PolynomialGrid.projectiveChartEval d (Polynomial.ofFn (d + 1) c) (chart v) := by
  classical
  by_cases hv : v.1 = 0
  · simp only [binaryEval, rayScale, chart, hv, ↓reduceIte,
      PolynomialGrid.projectiveChartEval]
    rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
    · simp [Polynomial.ofFn_coeff_eq_val_of_lt, mul_comm]
    · intro k hk hkd
      have hlt : k.val < d := by
        have hne : k.val ≠ d := fun h => hkd (Fin.ext h)
        omega
      simp [zero_pow (by omega : d - k.val ≠ 0)]
    · simp
  · simp only [rayScale, chart, hv, ↓reduceIte, PolynomialGrid.projectiveChartEval]
    rw [Polynomial.ofFn_eq_sum_monomial]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.mul_sum]
    unfold binaryEval
    apply Finset.sum_congr rfl
    intro k hk
    have hkd : k.val ≤ d := Nat.le_of_lt_succ k.isLt
    rw [div_pow]
    have hp : v.1 ^ k.val ≠ 0 := pow_ne_zero _ hv
    have he : v.1 ^ d = v.1 ^ (d - k.val) * v.1 ^ k.val := by
      rw [← pow_add, Nat.sub_add_cancel hkd]
    rw [he]
    field_simp

/-- Binary homogeneous coefficient recovery on arbitrary nonzero ray representatives,
including representatives whose first coordinate is zero. -/
theorem binary_coeff_zero_of_ray_grid (d : ℕ) (c : Fin (d + 1) → K)
    (S : Finset (K × K)) (hnz : ∀ v ∈ S, NonzeroRay v)
    (hdist : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → DistinctRays v w)
    (hcard : d + 1 ≤ S.card) (heval : ∀ v ∈ S, binaryEval d c v = 0) :
    c = 0 := by
  classical
  have hinj : Set.InjOn chart (↑S : Set (K × K)) := by
    intro v hv w hw he
    by_contra hne
    exact chart_ne_of_distinct v w (hdist v hv w hw hne) he
  have hp : Polynomial.ofFn (d + 1) c = 0 := by
    apply PolynomialGrid.eq_zero_of_projective_chart_grid _ d
      (Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) c)) (S.image chart)
    · simpa only [Finset.card_image_iff.mpr hinj] using hcard
    · intro r hr
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
      have h := heval v hv
      rw [binaryEval_chart] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (rayScale_ne_zero v (hnz v hv)))
  apply Polynomial.injective_ofFn (d + 1)
  simpa using hp

/-- Finite-dimensional injectivity gives explicit linear recovery weights. -/
theorem exists_recovery_weights {E X : Type*} [Fintype E] [Fintype X] [DecidableEq E]
    (A : Matrix X E K)
    (hinj : ∀ c : E → K, A.mulVec c = 0 → c = 0) :
    ∃ B : Matrix E X K, B * A = 1 := by
  classical
  let f := Matrix.toLin' A
  have hf : LinearMap.ker f = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    apply (injective_iff_map_eq_zero f).mpr
    exact hinj
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have h := congrArg LinearMap.toMatrix' hg
  simpa [LinearMap.toMatrix'_comp, f] using h

/-- Independent linear recovery in each coordinate recovers a tensor coefficient. -/
theorem tensor_recovery {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E X : ι → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (E i)]
    (A : ∀ i, Matrix (X i) (E i) K) (B : ∀ i, Matrix (E i) (X i) K)
    (hBA : ∀ i, B i * A i = 1) (c : (∀ i, E i) → K) (e : ∀ i, E i) :
    (∑ x : ∀ i, X i, (∏ i, B i (e i) (x i)) *
      (∑ f : ∀ i, E i, c f * ∏ i, A i (x i) (f i))) = c e := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hs : ∀ f : ∀ i, E i,
      (∑ x : ∀ i, X i, (∏ i, B i (e i) (x i)) *
        (c f * ∏ i, A i (x i) (f i))) =
      c f * ∏ i, (if e i = f i then 1 else 0) := by
    intro f
    calc
      _ = c f * ∑ x : ∀ i, X i, ∏ i, B i (e i) (x i) * A i (x i) (f i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.prod_mul_distrib]
        ring
      _ = c f * ∏ i, ∑ x : X i, B i (e i) x * A i x (f i) := by
        rw [Fintype.prod_sum]
      _ = _ := by
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        have h := congrFun (congrFun (hBA i) (e i)) (f i)
        simpa only [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [hs]
  rw [Finset.sum_eq_single e]
  · simp
  · intro f hf hfe
    have hne : ∃ i, e i ≠ f i := by
      by_contra h
      push Not at h
      exact hfe (funext h).symm
    obtain ⟨i, hi⟩ := hne
    have hz : (∏ j, (if e j = f j then (1 : K) else 0)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
    simp [hz]
  · simp

/-- Evaluation of a fixed-multidegree homogeneous coefficient array. -/
noncomputable def multihomogeneousEval {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    (c : (∀ i, Fin (d i + 1)) → K) (v : ι → K × K) : K :=
  ∑ e, c e * ∏ i, (v i).1 ^ (d i - (e i).val) * (v i).2 ^ (e i).val

/-- Product grids of arbitrary distinct nonzero projective ray representatives
uniquely determine a fixed-multidegree homogeneous coefficient array. -/
theorem coefficients_zero_of_ray_product_grid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (c : (∀ i, Fin (d i + 1)) → K)
    (S : ι → Finset (K × K))
    (hnz : ∀ i v, v ∈ S i → NonzeroRay v)
    (hdist : ∀ i v, v ∈ S i → ∀ w, w ∈ S i → v ≠ w → DistinctRays v w)
    (hcard : ∀ i, d i + 1 ≤ (S i).card)
    (heval : ∀ v : ι → K × K, (∀ i, v i ∈ S i) → multihomogeneousEval d c v = 0) :
    c = 0 := by
  classical
  let A : ∀ i, Matrix (S i) (Fin (d i + 1)) K :=
    fun i v k => v.val.1 ^ (d i - k.val) * v.val.2 ^ k.val
  have hA : ∀ i, ∃ B : Matrix (Fin (d i + 1)) (S i) K, B * A i = 1 := by
    intro i
    apply exists_recovery_weights
    intro a ha
    apply binary_coeff_zero_of_ray_grid (d i) a (S i) (hnz i) (hdist i) (hcard i)
    intro v hv
    have h := congrFun ha ⟨v, hv⟩
    simpa [Matrix.mulVec, dotProduct, A, binaryEval, mul_assoc, mul_comm, mul_left_comm] using h
  choose B hB using hA
  funext e
  have hr := tensor_recovery A B hB c e
  have hz : ∀ x : ∀ i, S i,
      (∑ f : ∀ i, Fin (d i + 1), c f * ∏ i, A i (x i) (f i)) = 0 := by
    intro x
    exact heval (fun i => (x i).val) (fun i => (x i).property)
  simp_rw [hz, mul_zero, Finset.sum_const_zero] at hr
  exact hr.symm

/-- The finite product-grid theorem for actual multihomogeneous polynomials in
independent two-coordinate pairs. Grid elements are literal vectors; no chart
restriction is imposed, and any nonzero rescaling of a representative is allowed. -/
theorem polynomial_eq_zero_of_ray_product_grid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (P : MvPolynomial (ι × Bool) K)
    (hhom : ∀ a ∈ P.support, ∀ i, a (i, false) + a (i, true) = d i)
    (S : ι → Finset (K × K))
    (hnz : ∀ i v, v ∈ S i → NonzeroRay v)
    (hdist : ∀ i v, v ∈ S i → ∀ w, w ∈ S i → v ≠ w → DistinctRays v w)
    (hcard : ∀ i, d i + 1 ≤ (S i).card)
    (heval : ∀ v : ι → K × K, (∀ i, v i ∈ S i) →
      MvPolynomial.eval (fun x => if x.2 then (v x.1).2 else (v x.1).1) P = 0) :
    P = 0 := by
  apply ProjectivePolynomialTransport.eq_zero_of_pairedCoefficients_eq_zero d P hhom
  have hc := coefficients_zero_of_ray_product_grid d
    (ProjectivePolynomialTransport.pairedCoefficients d P) S hnz hdist hcard
    (fun v hv => by
      simpa only [multihomogeneousEval] using
        (ProjectivePolynomialTransport.eval_transport d P hhom v).symm.trans (heval v hv))
  exact fun e => congrFun hc e

/-- The paper's uniform degree-at-most-d formulation: each pair is homogeneous,
but its degree may differ from the degrees of the other pairs. -/
theorem polynomial_eq_zero_of_bounded_ray_product_grid
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ℕ) (d : ι → ℕ) (hd : ∀ i, d i ≤ D) (P : MvPolynomial (ι × Bool) K)
    (hhom : ∀ a ∈ P.support, ∀ i, a (i, false) + a (i, true) = d i)
    (S : ι → Finset (K × K))
    (hnz : ∀ i v, v ∈ S i → NonzeroRay v)
    (hdist : ∀ i v, v ∈ S i → ∀ w, w ∈ S i → v ≠ w → DistinctRays v w)
    (hcard : ∀ i, D + 1 ≤ (S i).card)
    (heval : ∀ v : ι → K × K, (∀ i, v i ∈ S i) →
      MvPolynomial.eval (fun x => if x.2 then (v x.1).2 else (v x.1).1) P = 0) :
    P = 0 :=
  polynomial_eq_zero_of_ray_product_grid d P hhom S hnz hdist
    (fun i => (Nat.add_le_add_right (hd i) 1).trans (hcard i)) heval

/-- A nonzero actual multihomogeneous polynomial has a nonvanishing product-grid
point; the chosen values are the given physical ray representatives. -/
theorem exists_nonzero_on_ray_product_grid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (P : MvPolynomial (ι × Bool) K) (hP : P ≠ 0)
    (hhom : ∀ a ∈ P.support, ∀ i, a (i, false) + a (i, true) = d i)
    (S : ι → Finset (K × K))
    (hnz : ∀ i v, v ∈ S i → NonzeroRay v)
    (hdist : ∀ i v, v ∈ S i → ∀ w, w ∈ S i → v ≠ w → DistinctRays v w)
    (hcard : ∀ i, d i + 1 ≤ (S i).card) :
    ∃ v : ι → K × K, (∀ i, v i ∈ S i) ∧
      MvPolynomial.eval (fun x => if x.2 then (v x.1).2 else (v x.1).1) P ≠ 0 := by
  by_contra h
  push Not at h
  exact hP (polynomial_eq_zero_of_ray_product_grid d P hhom S hnz hdist hcard h)

/-- Infinite product ray grids determine every fixed-multidegree polynomial. -/
theorem polynomial_eq_zero_of_infinite_ray_product_grid
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (P : MvPolynomial (ι × Bool) K)
    (hhom : ∀ a ∈ P.support, ∀ i, a (i, false) + a (i, true) = d i)
    (S : ι → Set (K × K)) (hinf : ∀ i, (S i).Infinite)
    (hnz : ∀ i v, v ∈ S i → NonzeroRay v)
    (hdist : ∀ i v, v ∈ S i → ∀ w, w ∈ S i → v ≠ w → DistinctRays v w)
    (heval : ∀ v : ι → K × K, (∀ i, v i ∈ S i) →
      MvPolynomial.eval (fun x => if x.2 then (v x.1).2 else (v x.1).1) P = 0) :
    P = 0 := by
  classical
  choose T hsub hfin hcard using fun i => (hinf i).exists_subset_ncard_eq (d i + 1)
  apply polynomial_eq_zero_of_ray_product_grid d P hhom (fun i => (hfin i).toFinset)
  · intro i v hv
    exact hnz i v (hsub i ((hfin i).mem_toFinset.mp hv))
  · intro i v hv w hw hne
    exact hdist i v (hsub i ((hfin i).mem_toFinset.mp hv))
      w (hsub i ((hfin i).mem_toFinset.mp hw)) hne
  · intro i
    rw [← Set.ncard_eq_toFinset_card (T i) (hfin i), hcard i]
  · intro v hv
    exact heval v (fun i => hsub i ((hfin i).mem_toFinset.mp (hv i)))

end AmplitudeNorm.ProjectiveGrid
