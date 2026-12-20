import AmplitudeNorm.CoherentControlResumeTransitionLines

/-! Finite orthogonally available rays restrict directed transition families
to one fixed nilpotent line. Physical availability of the independent boundary
grid is kept explicit until supplied by the native-circuit bridge. -/
noncomputable section
namespace AmplitudeNorm.CoherentControl
open CompactUnary

/-- The ordinary trace vanishes because the two distinguished input branches
are orthogonal; the other input operator is arbitrary. -/
theorem transitionFamily_trace_zero {n : ℕ} (U : BipartiteMatrix (Bits n))
    (hU : U * U.conjTranspose = 1) (B : Matrix (Bits n) (Bits n) ℂ) :
    (transitionFamily U B).trace = 0 := by
  have hu : U.conjTranspose * U = 1 := mul_eq_one_comm.mp hU
  have hlocal : localMatrixUnit (α := Bits n) false false + localMatrixUnit true true = 1 := by
    ext ⟨a,s⟩ ⟨b,t⟩
    cases a <;> cases b <;> simp [localMatrixUnit, Matrix.kronecker_apply, Matrix.single, Matrix.one_apply]
  have ht : transportedUnit U false false + transportedUnit U true true = 1 := by
    simp only [transportedUnit, ← Matrix.mul_add, ← Matrix.add_mul, hlocal,
      Matrix.mul_one, hu]
  have hc (s t : Bits n) : transportedUnit U false false (true,t) (false,s) +
      transportedUnit U true true (true,t) (false,s) = 0 := by
    have he := congrArg (fun M : BipartiteMatrix (Bits n) => M (true,t) (false,s)) ht
    simpa [Matrix.one_apply] using he
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool, transitionFamily,
    ← Finset.sum_add_distrib, ← mul_add]
  simp [add_comm, hc]

/-- Boolean matrix notation converted back to the native unary wire type. -/
def wireUnary (M : Matrix Bool Bool ℂ) : QMatrix 1 :=
  fun y x => M (y 0) (x 0)

@[simp] theorem boolUnary_wireUnary (M : Matrix Bool Bool ℂ) : boolUnary (wireUnary M) = M := rfl
@[simp] theorem wireUnary_boolUnary (M : QMatrix 1) : wireUnary (boolUnary M) = M := by
  apply boolUnary_injective
  simp

@[simp] theorem wireUnary_trace (M : Matrix Bool Bool ℂ) : (wireUnary M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, unary_sum, Fintype.sum_bool, wireUnary]
  exact add_comm _ _

/-- Finite orthogonal rays and an infinite physically available product
boundary grid force the actual ancillary transition family either to vanish
or to occupy one fixed nonzero square-zero line. The grid premise is only
physical availability, not the transition restriction being proved. -/
theorem transitionFamily_nilpotent_line_of_finite_orthogonal_rays
    {G : Library} {n : ℕ} (hf : (orthogonalRaySet G).Finite)
    (v : Fin 3 → UnaryState) (hv : ∀ i, OrthogonalClosureState G (v i))
    (hd : Pairwise (fun i j => ProjectiveGrid.DistinctRays (coordinates (v i)) (coordinates (v j))))
    (U : BipartiteMatrix (Bits n)) (hU : U * U.conjTranspose = 1)
    (S : (Bool × Fin n) → Set ℂ) (hS : ∀ i, (S i).Infinite)
    (hphysical : ∀ x : (Bool × Fin n) → ℂ, (∀ i, x i ∈ S i) →
      wireUnary (transitionFamily U (affineBoundaryMatrix x)) ∈ PhysicalFlowClosure.physicalClosure G 1) :
    (∀ B : Matrix (Bits n) (Bits n) ℂ, transitionFamily U B = 0) ∨
      ∃ A : Matrix Bool Bool ℂ, A ≠ 0 ∧ A*A = 0 ∧
        ∀ B : Matrix (Bits n) (Bits n) ℂ, ∃ c : ℂ, transitionFamily U B = c • A := by
  classical
  obtain ⟨L, hLf, hL, hcover⟩ := finite_tracefree_projective_cover hf v hv hd
  letI : Fintype L := hLf.fintype
  let N : QMatrix 1 := nilpotentRayMatrix (1,0)
  have hN : N ≠ 0 := nilpotentRayMatrix_nonzero _ (Or.inl one_ne_zero)
  let lines : Option L → Matrix Bool Bool ℂ := fun j => boolUnary (j.elim N Subtype.val)
  have hnonzero (j : Option L) : lines j ≠ 0 := by
    intro hz
    have he : j.elim N Subtype.val = 0 := boolUnary_injective hz
    cases j with
    | none => exact hN he
    | some j => exact (hL j.val j.property).1 he
  have hgrid (x : (Bool × Fin n) → ℂ) (hx : ∀ i, x i ∈ S i) :
      ∃ j : Option L, ∃ c : ℂ, transitionFamily U (affineBoundaryMatrix x) = c • lines j := by
    let M := wireUnary (transitionFamily U (affineBoundaryMatrix x))
    by_cases hm : M = 0
    · refine ⟨none, 0, ?_⟩
      have he := congrArg boolUnary hm
      simpa only [M, boolUnary_wireUnary, boolUnary_zero, zero_smul] using he
    · obtain ⟨A, ha, c, _, hc⟩ := hcover M (hphysical x hx)
        (by simp only [M, wireUnary_trace, transitionFamily_trace_zero U hU]) hm
      refine ⟨some ⟨A,ha⟩, c, ?_⟩
      simpa only [M, boolUnary_wireUnary, boolUnary_smul, lines, Option.elim] using congrArg boolUnary hc
  obtain ⟨j, hj⟩ := transitionFamily_fixed_line_of_grid U lines hnonzero S hS hgrid
  cases j with
  | none =>
    refine Or.inr ⟨lines none, hnonzero none, ?_, hj⟩
    change boolUnary N * boolUnary N = 0
    rw [← boolUnary_mul, nilpotentRayMatrix_square, boolUnary_zero]
  | some j =>
    rcases (hL j.val j.property).2.2 with hu | hn
    · exact Or.inl (transitionFamily_scalarUnitary_line_zero U hU j.val hu
        (hL j.val j.property).2.1 hj)
    · refine Or.inr ⟨lines (some j), hnonzero (some j), ?_, hj⟩
      change boolUnary j.val * boolUnary j.val = 0
      rw [← boolUnary_mul, hn, boolUnary_zero]

end AmplitudeNorm.CoherentControl
