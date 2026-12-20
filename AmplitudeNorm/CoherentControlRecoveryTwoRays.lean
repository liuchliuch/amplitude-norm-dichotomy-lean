import AmplitudeNorm.CoherentControlRecoveryPhysicalGrid

/-! The computational two-orthogonal-ray obstruction. No three-ray frame is
assumed. All polynomial identities start from actual physical transition grids. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentControl CompactUnary MvPolynomial StateTensorPolynomial MultiaffineFactors

/-- In the two computational ray case every orthogonally available state has
one zero coordinate. -/
theorem orthogonal_coordinates_product_zero {G : Library}
    (hQ : ∀ q ∈ orthogonalRaySet G, q = none ∨ q = some 0)
    (v : UnaryState) (hv : OrthogonalClosureState G v) :
    (coordinates v).1 * (coordinates v).2 = 0 := by
  have h := hQ _ ⟨v,hv,rfl⟩
  by_cases h0 : (coordinates v).1 = 0
  · simp [h0]
  · simp only [ProjectiveGrid.chart, h0, ↓reduceIte, Option.some.injEq,
      Option.some_ne_none, false_or] at h
    have h1 := (div_eq_zero_iff.mp h).resolve_right h0
    simp [h1]

/-- The paper's `ab=ac=0` identities follow from actual column/adjoint-column
orthogonal preparation, with no reversibility or determinant assumption. -/
theorem two_ray_tracefree_column_products {G : Library}
    (hQ : ∀ q ∈ orthogonalRaySet G, q = none ∨ q = some 0)
    (M : QMatrix 1) (hm : M ∈ PhysicalFlowClosure.physicalClosure G 1)
    (ht : M.trace = 0) (b : Bool) :
    (boolUnary M) false b * (boolUnary M) true b = 0 := by
  by_cases hn : unaryColumn M b = 0
  · have h := congrArg (fun v : UnaryState => v (fun _ => false) Fin.elim0) hn
    change M (fun _ => false) (fun _ => b) = 0 at h
    change M (fun _ => false) (fun _ => b) * _ = 0
    rw [h,zero_mul]
  · exact orthogonal_coordinates_product_zero hQ _
      (tracefree_column_orthogonalState M hm ht b hn)

/-- A zero tensor polynomial has every Boolean coefficient zero. -/
theorem tensor_coefficients_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    (T : (σ → Bool) → ℂ) (h : tensorPolynomial T = 0) : ∀ b, T b = 0 := by
  intro b
  have he := congrArg (fun P : MvPolynomial σ ℂ => P.coeff (booleanExponent b)) h
  simpa [coeff_tensorPolynomial] using he

/-- A polynomial coordinate of the transition family controls every arbitrary
ancillary operator, not just the physical product inputs. -/
theorem transition_coordinate_zero_of_polynomial {n : ℕ}
    (U : BipartiteMatrix (Bits n)) (a b : Bool)
    (h : tensorPolynomial (fun x => transitionCoefficientTensor U x (a,b)) = 0) :
    ∀ B : Matrix (Bits n) (Bits n) ℂ, transitionFamily U B a b = 0 := by
  intro B
  rw [← transitionCoefficientTensor_sum U B (a,b)]
  simp [tensor_coefficients_zero _ h]

/-- On an independent infinite grid, the two products from the actual
tracefree columns force the entire transition family to be antidiagonal.
The diagonal alternative is eliminated by unitary block transport. -/
theorem transition_antidiagonal_of_grid {n : ℕ}
    (U : BipartiteMatrix (Bits n)) (hU : U * U.conjTranspose = 1)
    (S : (Bool × Fin n) → Set ℂ) (hS : ∀ i, (S i).Infinite)
    (hgrid : ∀ x : (Bool × Fin n) → ℂ, (∀ i, x i ∈ S i) → ∀ b : Bool,
      transitionFamily U (affineBoundaryMatrix x) false b *
      transitionFamily U (affineBoundaryMatrix x) true b = 0) :
    ∀ B : Matrix (Bits n) (Bits n) ℂ,
      transitionFamily U B false false = 0 ∧ transitionFamily U B true true = 0 := by
  let P (a b : Bool) : MvPolynomial (Bool × Fin n) ℂ :=
    tensorPolynomial (fun x => transitionCoefficientTensor U x (a,b))
  have hp (b : Bool) : P false b * P true b = 0 := by
    apply PolynomialGrid.eq_zero_of_infinite_affine_grid _ S hS
    intro x hx
    simp only [map_mul, P, ProductTensorPolynomials.eval_tensorPolynomial]
    change (∑ t, transitionCoefficientTensor U t (false,b) * affineTensor x t) *
      (∑ t, transitionCoefficientTensor U t (true,b) * affineTensor x t) = 0
    simpa only [transitionCoefficientTensor_affine_sum] using hgrid x hx b
  have hz (a b : Bool) (h : P a b = 0) := transition_coordinate_zero_of_polynomial U a b h
  have ht (B : Matrix (Bits n) (Bits n) ℂ) :
      transitionFamily U B false false + transitionFamily U B true true = 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool, add_comm] using
      transitionFamily_trace_zero U hU B
  rcases mul_eq_zero.mp (hp false) with h00 | h10
  · intro B
    have h := hz false false h00 B
    exact ⟨h, by simpa only [h,zero_add] using ht B⟩
  · rcases mul_eq_zero.mp (hp true) with h01 | h11
    · have hall := transitionFamily_diagonal_implies_zero U hU
        (hz false true h01) (hz true false h10)
      intro B
      simp [hall B]
    · intro B
      have h := hz true true h11 B
      exact ⟨by simpa only [h,add_zero] using ht B, h⟩

/-- Original filter/coherence assumptions discharge the entire physical grid
in the two-computational-ray branch. -/
theorem two_ray_coherent_transition_antidiagonal {G : Library} {n : ℕ}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (hQ : ∀ q ∈ orthogonalRaySet G, q = none ∨ q = some 0)
    (U : QMatrix (n+1)) (hU : U * U.conjTranspose = 1)
    (hu : U ∈ rectangularClosure G (n+1) (n+1)) :
    ∀ B : Matrix (Bits n) (Bits n) ℂ,
      transitionFamily (lastWireMatrix U) B false false = 0 ∧
      transitionFamily (lastWireMatrix U) B true true = 0 := by
  apply transition_antidiagonal_of_grid (lastWireMatrix U) (lastWireMatrix_unitary U hU)
    (directedAffineGrid G) (directedAffineGrid_infinite hfilter hcoh)
  intro x hx b
  have hm := affine_transition_available U hu x (fun i => hx (false,i)) (by
    intro i
    have hi := hx (true,i)
    change x (true,i) ∈ star '' affineClosureRays G at hi
    obtain ⟨z,hz,he⟩ := hi
    simpa only [← he, star_star] using hz)
  exact two_ray_tracefree_column_products hQ _ hm
    (by rw [wireUnary_trace]; exact transitionFamily_trace_zero _ (lastWireMatrix_unitary U hU) _) b

/-- Block duality converts diagonal transition vanishing to block diagonality
of the transported computational projectors. This is the local commutation
step in the two-ray exclusion, not a granted physical change of frame. -/
theorem transported_diagonal_blockDiagonal {α : Type*} [Fintype α] [DecidableEq α]
    (U : BipartiteMatrix α) (b : Bool)
    (hz : ∀ B : Matrix α α ℂ, transitionFamily U B b b = 0) :
    InputBlockDiagonal (transportedUnit U b b) := by
  have hl (s t : α) : transportedUnit U b b (true,t) (false,s) = 0 := by
    simpa only [transitionFamily_single] using hz (Matrix.single s t 1)
  refine ⟨?_, fun s t => hl t s⟩
  intro s t
  have hstar := congrArg star (hl s t)
  have he := congrArg (fun M : BipartiteMatrix α => M (false,s) (true,t))
    (transportedUnit_adjoint U b b)
  simpa only [Matrix.conjTranspose_apply, star_zero] using he.symm.trans hstar

/-- Both transported computational projectors preserve the distinguished
input sectors in the original two-ray case. -/
theorem two_ray_transported_projectors_blockDiagonal {G : Library} {n : ℕ}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (hQ : ∀ q ∈ orthogonalRaySet G, q = none ∨ q = some 0)
    (U : QMatrix (n+1)) (hU : U * U.conjTranspose = 1)
    (hu : U ∈ rectangularClosure G (n+1) (n+1)) (b : Bool) :
    InputBlockDiagonal (transportedUnit (lastWireMatrix U) b b) := by
  apply transported_diagonal_blockDiagonal
  intro B
  have h := two_ray_coherent_transition_antidiagonal hfilter hcoh hQ U hU hu B
  cases b
  · exact h.1
  · exact h.2

end AmplitudeNorm.CoherentControlRecovery
