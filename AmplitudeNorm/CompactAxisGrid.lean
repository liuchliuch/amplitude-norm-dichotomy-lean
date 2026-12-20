import AmplitudeNorm.CompactAxisPencil
import AmplitudeNorm.CompactUnaryBoundaryGrid
import Mathlib.Algebra.MvPolynomial.Funext

/-! Tensorization of the exact four-point test and symbolic monomial rigidity.
The grids contain four nonharmonic rays, not five generic rays. -/
noncomputable section
namespace AmplitudeNorm.CompactAxis
open ProjectiveGrid MvPolynomial
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- A matrix depending homogeneously and linearly on each independent binary
boundary. This is a statement about the actual matrix entries. -/
def SeparatelyLinear (T : (ι → K × K) → TwoMatrix K) : Prop :=
  ∀ x i v, T (Function.update x i v) =
    pencil (T (Function.update x i ((1,0) : K × K))) (T (Function.update x i ((0,1) : K × K))) v

/-- Extend one boundary at a time; the exceptional harmonic four-set is the
only obstruction. Singular/diagonal/antidiagonal membership then holds at
every product boundary, including zero coordinates and points at infinity. -/
theorem three_loci_of_nonharmonic_product_grid
    (T : (ι → K × K) → TwoMatrix K) (hT : SeparatelyLinear T)
    (E : ι → Fin 4 → K × K)
    (hd : ∀ i j k, j ≠ k → DistinctRays (E i j) (E i k))
    (hnh : ∀ i, ¬ ProjectivelyHarmonic (E i))
    (hg : ∀ f : ι → Fin 4, InThreeLoci (T (fun i => E i (f i)))) :
    ∀ x, InThreeLoci (T x) := by
  have hstep : ∀ S : Finset ι, ∀ x : ι → K × K,
      (∀ i, i ∉ S → ∃ j, x i = E i j) → InThreeLoci (T x) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro x hx
      choose f hf using fun i => hx i (Finset.notMem_empty i)
      have he : x = fun i => E i (f i) := funext hf
      rw [he]
      exact hg f
    | @insert i S hi ih =>
      intro x hx
      have hp : ∀ j, InThreeLoci (T (Function.update x i (E i j))) := by
        intro j
        apply ih
        intro k hk
        by_cases he : k = i
        · subst k
          exact ⟨j, by simp⟩
        · obtain ⟨l,hl⟩ := hx k (by simp [he, hk])
          exact ⟨l, by simpa [Function.update_of_ne he] using hl⟩
      have h := nonharmonic_four_point_pencil (E i) (hd i) (hnh i)
        (T (Function.update x i ((1,0) : K × K))) (T (Function.update x i ((0,1) : K × K)))
        (fun j => by rw [← hT]; exact hp j)
      have hx' : InThreeLoci
          (pencil (T (Function.update x i ((1,0) : K × K))) (T (Function.update x i ((0,1) : K × K))) (x i)) := by
        rcases h with h | h | h
        · exact Or.inl (h (x i))
        · exact Or.inr (Or.inl (h (x i)))
        · exact Or.inr (Or.inr (h (x i)))
      rw [← hT x i (x i), Function.update_eq_self] at hx'
      exact hx'
  intro x
  exact hstep Finset.univ x (by simp)

/-- Exact symbolic cancellation over a domain. Four vanishing products force
one fixed monomial support pattern unless the determinant itself vanishes. -/
theorem fixed_pattern_of_four_products {R : Type*} [CommRing R] [IsDomain R]
    (a b c d : R) (h₁ : (a*d-b*c)*a*b = 0) (h₂ : (a*d-b*c)*c*d = 0)
    (h₃ : (a*d-b*c)*a*c = 0) (h₄ : (a*d-b*c)*b*d = 0) :
    a*d-b*c = 0 ∨ (b = 0 ∧ c = 0) ∨ (a = 0 ∧ d = 0) := by
  by_cases hD : a*d-b*c = 0
  · exact Or.inl hD
  have h₁' : a*b = 0 := (mul_eq_zero.mp (by simpa only [mul_assoc] using h₁)).resolve_left hD
  have h₂' : c*d = 0 := (mul_eq_zero.mp (by simpa only [mul_assoc] using h₂)).resolve_left hD
  have h₃' : a*c = 0 := (mul_eq_zero.mp (by simpa only [mul_assoc] using h₃)).resolve_left hD
  have h₄' : b*d = 0 := (mul_eq_zero.mp (by simpa only [mul_assoc] using h₄)).resolve_left hD
  by_cases ha : a = 0
  · by_cases hd : d = 0
    · exact Or.inr (Or.inr ⟨ha,hd⟩)
    · exact Or.inr (Or.inl ⟨(mul_eq_zero.mp h₄').resolve_right hd,
        (mul_eq_zero.mp h₂').resolve_right hd⟩)
  · exact Or.inr (Or.inl ⟨(mul_eq_zero.mp h₁').resolve_left ha,
      (mul_eq_zero.mp h₃').resolve_left ha⟩)

/-- Actual polynomial matrices whose every scalar evaluation lies in the
three loci lie identically in one locus. No point-dependent choice survives. -/
theorem polynomial_matrix_fixed_pattern {σ : Type*} [Infinite K]
    (M : TwoMatrix (MvPolynomial σ K))
    (h : ∀ x : σ → K, InThreeLoci (fun i j => eval x (M i j))) :
    M.det = 0 ∨ (M 0 1 = 0 ∧ M 1 0 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0) := by
  have hp (i j k l : Fin 2)
      (hv : ∀ x : σ → K, Matrix.det (fun i j => eval x (M i j)) *
        eval x (M i j) * eval x (M k l) = 0) : M.det * M i j * M k l = 0 := by
    apply MvPolynomial.funext
    intro x
    have hx := hv x
    erw [Matrix.det_fin_two] at hx
    simpa only [Matrix.det_fin_two, map_sub, map_mul, map_zero] using hx
  have h₁ : M.det * M 0 0 * M 0 1 = 0 := by
    apply hp
    intro x
    rcases h x with hz | hd | ha
    · simp [hz]
    · simp [hd.1]
    · simp [ha.1]
  have h₂ : M.det * M 1 0 * M 1 1 = 0 := by
    apply hp
    intro x
    rcases h x with hz | hd | ha
    · simp [hz]
    · simp [hd.2]
    · simp [ha.2]
  have h₃ : M.det * M 0 0 * M 1 0 = 0 := by
    apply hp
    intro x
    rcases h x with hz | hd | ha
    · simp [hz]
    · simp [hd.2]
    · simp [ha.1]
  have h₄ : M.det * M 0 1 * M 1 1 = 0 := by
    apply hp
    intro x
    rcases h x with hz | hd | ha
    · simp [hz]
    · simp [hd.1]
    · simp [ha.2]
  simp only [Matrix.det_fin_two] at *
  exact fixed_pattern_of_four_products _ _ _ _ h₁ h₂ h₃ h₄

/-- Scalar tensor contraction is exactly linear in every homogeneous boundary. -/
theorem boundaryContract_update (a : (ι → Bool) → K) (x : ι → K × K) (i : ι) (v : K × K) :
    CompactUnary.boundaryContract a (Function.update x i v) =
      v.1 * CompactUnary.boundaryContract a (Function.update x i ((1,0) : K × K)) +
      v.2 * CompactUnary.boundaryContract a (Function.update x i ((0,1) : K × K)) := by
  have hp (b : ι → Bool) (w : K × K) :
      (∏ j, if b j then (Function.update x i w j).2 else (Function.update x i w j).1) =
      (if b i then w.2 else w.1) * ∏ j ∈ Finset.univ.erase i, if b j then (x j).2 else (x j).1 := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => if b j then (Function.update x i w j).2 else (Function.update x i w j).1)
      (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [CompactUnary.boundaryContract, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  rw [hp b v, hp b ((1,0) : K × K), hp b ((0,1) : K × K)]
  cases b i <;> simp <;> ring

/-- The actual homogeneous contraction matrix of a coefficient tensor. -/
def boundaryMatrix (a : Fin 2 → Fin 2 → (ι → Bool) → K) (x : ι → K × K) : TwoMatrix K :=
  fun i j => CompactUnary.boundaryContract (a i j) x

def boundaryMatrixPolynomial (a : Fin 2 → Fin 2 → (ι → Bool) → K) :
    TwoMatrix (MvPolynomial (ι × Bool) K) :=
  fun i j => CompactUnary.boundaryPolynomial (a i j)

theorem boundaryMatrix_separatelyLinear (a : Fin 2 → Fin 2 → (ι → Bool) → K) :
    SeparatelyLinear (boundaryMatrix a) := by
  intro x i v
  ext r s
  exact boundaryContract_update (a r s) x i v

theorem eval_boundaryMatrixPolynomial (a : Fin 2 → Fin 2 → (ι → Bool) → K)
    (x : (ι × Bool) → K) :
    (fun i j => eval x (boundaryMatrixPolynomial a i j)) =
      boundaryMatrix a (fun i => (x (i,false),x (i,true))) := by
  funext i j
  change eval x (CompactUnary.boundaryPolynomial (a i j)) =
    CompactUnary.boundaryContract (a i j) (fun i => (x (i,false),x (i,true)))
  have he : (fun p : ι × Bool => if p.2 then x (p.1,true) else x (p.1,false)) = x := by
    funext p
    rcases p with ⟨k,b⟩
    cases b <;> rfl
  have h := CompactUnary.eval_boundaryPolynomial (a i j) (fun i => (x (i,false),x (i,true)))
  exact (congrArg (fun z => eval z (CompactUnary.boundaryPolynomial (a i j))) he).symm.trans h

/-- The grid form of symbolic monomial contraction rigidity: a nonzero
symbolic determinant forces one fixed diagonal or antidiagonal coefficient
pattern on the whole tensor contraction, independent of all boundaries. -/
theorem boundaryMatrix_fixed_pattern_of_nonharmonic_grid [Infinite K]
    (a : Fin 2 → Fin 2 → (ι → Bool) → K) (E : ι → Fin 4 → K × K)
    (hd : ∀ i j k, j ≠ k → DistinctRays (E i j) (E i k))
    (hnh : ∀ i, ¬ ProjectivelyHarmonic (E i))
    (hg : ∀ f : ι → Fin 4, InThreeLoci (boundaryMatrix a (fun i => E i (f i)))) :
    (boundaryMatrixPolynomial a).det = 0 ∨
      (boundaryMatrixPolynomial a 0 1 = 0 ∧ boundaryMatrixPolynomial a 1 0 = 0) ∨
      (boundaryMatrixPolynomial a 0 0 = 0 ∧ boundaryMatrixPolynomial a 1 1 = 0) := by
  apply polynomial_matrix_fixed_pattern
  intro x
  rw [eval_boundaryMatrixPolynomial]
  exact three_loci_of_nonharmonic_product_grid (boundaryMatrix a)
    (boundaryMatrix_separatelyLinear a) E hd hnh hg _

/-- Computational basis boundaries recover the actual tensor coefficients. -/
theorem boundaryContract_basis (a : (ι → Bool) → K) (b : ι → Bool) :
    CompactUnary.boundaryContract a (fun i => if b i then ((0,1) : K × K) else ((1,0) : K × K)) = a b := by
  unfold CompactUnary.boundaryContract
  rw [Finset.sum_eq_single b]
  · have hp : (∏ i, if b i then (if b i then ((0,1) : K × K) else ((1,0) : K × K)).2
        else (if b i then ((0,1) : K × K) else ((1,0) : K × K)).1) = (1 : K) := by
      apply Finset.prod_eq_one
      intro i hi
      cases b i <;> rfl
    erw [hp, mul_one]
  · intro c hc hcb
    have hn : ∃ i, c i ≠ b i := Function.ne_iff.mp hcb
    obtain ⟨i,hi⟩ := hn
    have hz : (∏ j, if c j then (if b j then ((0,1) : K × K) else ((1,0) : K × K)).2
        else (if b j then ((0,1) : K × K) else ((1,0) : K × K)).1) = (0 : K) := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hc : c i <;> cases hb : b i <;> simp_all
    erw [hz, mul_zero]
  · simp

theorem coefficients_zero_of_boundaryPolynomial_zero (a : (ι → Bool) → K)
    (h : CompactUnary.boundaryPolynomial a = 0) : ∀ b, a b = 0 := by
  intro b
  have he := CompactUnary.eval_boundaryPolynomial a (fun i => if b i then ((0,1) : K × K) else ((1,0) : K × K))
  rw [h, map_zero, boundaryContract_basis] at he
  exact he.symm

/-- Coefficient-level form, ready to impose a fixed input-output parity on a
retained pair of a native tensor. It uses no generic physical boundary. -/
theorem coefficient_pattern_of_nonharmonic_grid [Infinite K]
    (a : Fin 2 → Fin 2 → (ι → Bool) → K) (E : ι → Fin 4 → K × K)
    (hd : ∀ i j k, j ≠ k → DistinctRays (E i j) (E i k))
    (hnh : ∀ i, ¬ ProjectivelyHarmonic (E i))
    (hg : ∀ f : ι → Fin 4, InThreeLoci (boundaryMatrix a (fun i => E i (f i))))
    (hdet : (boundaryMatrixPolynomial a).det ≠ 0) :
    ((∀ b, a 0 1 b = 0) ∧ (∀ b, a 1 0 b = 0)) ∨
      ((∀ b, a 0 0 b = 0) ∧ (∀ b, a 1 1 b = 0)) := by
  rcases boundaryMatrix_fixed_pattern_of_nonharmonic_grid a E hd hnh hg with hs | hD | hF
  · exact (hdet hs).elim
  · exact Or.inl ⟨coefficients_zero_of_boundaryPolynomial_zero _ hD.1,
      coefficients_zero_of_boundaryPolynomial_zero _ hD.2⟩
  · exact Or.inr ⟨coefficients_zero_of_boundaryPolynomial_zero _ hF.1,
      coefficients_zero_of_boundaryPolynomial_zero _ hF.2⟩

end AmplitudeNorm.CompactAxis
