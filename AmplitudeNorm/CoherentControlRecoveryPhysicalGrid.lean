import AmplitudeNorm.CoherentControlResumeNilpotentLines
import AmplitudeNorm.CompactBoundaryProducts

/-! Forward product boundaries for the nilpotent-transition argument.
We start from legal preparation circuits and normalize their scalar factors. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CompactUnary CircuitTensor CoherentControl

/-- The literal product amplitude of closure-valued unary states. -/
def productClosureState {n : ℕ} (v : Fin n → UnaryState) : Matrix (Bits n) (Bits 0) ℂ :=
  fun x _ => ∏ i, v i (fun _ => x i) Fin.elim0

/-- Parallel product preparation extends continuously from actual gadgets
with one common scalar, not from an assumed tensor-closure axiom. -/
theorem productClosureState_available {G : Library} {n : ℕ}
    (v : Fin n → UnaryState) (hv : ∀ i, v i ∈ rectangularClosure G 0 1) :
    productClosureState v ∈ rectangularClosure G 0 n := by
  have hpi : v ∈ closure (Set.pi Set.univ (fun _ : Fin n => rectangularActual G 0 1)) := by
    rw [closure_pi_set]
    exact fun i _ => hv i
  have him := image_closure_subset_closure_image
    (show Continuous (productClosureState (n := n)) by unfold productClosureState; fun_prop)
    (Set.mem_image_of_mem _ hpi)
  apply closure_mono ?_ him
  rintro _ ⟨w, hw, rfl⟩
  choose T c hc he using fun i => hw i (Set.mem_univ i)
  refine ⟨CompactBoundary.productState n T, ∏ i, c i,
    Finset.prod_ne_zero_iff.mpr (fun i _ => hc i), ?_⟩
  ext x z
  simp only [Matrix.smul_apply, smul_eq_mul, CompactBoundary.productState_matrix,
    productClosureState, ← he, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- The normalized affine ray is only a representative in scalar-saturated
closure. Its normalization is not introduced as a physical operation. -/
def affineUnaryState (z : ℂ) : UnaryState := fun x _ => if x 0 then z else 1

def affineClosureRays (G : Library) : Set ℂ :=
  {z | affineUnaryState z ∈ rectangularClosure G 0 1}

/-- Last-wire ordering is the literal ordering used by transitionMatrix. -/
def lastWireEquiv (n : ℕ) : (Bool × Bits n) ≃ Bits (n+1) where
  toFun p := join p.2 (fun _ => p.1)
  invFun x := (x (right n 1 0), x ∘ left n 1)
  left_inv p := by
    apply Prod.ext
    · simp [join, right]
    · exact join_left p.2 (fun _ => p.1)
  right_inv x := by
    have hr : (fun _ : Fin 1 => x (right n 1 0)) = x ∘ right n 1 := by
      funext i
      congr 1
      exact congrArg (right n 1) (Subsingleton.elim 0 i)
    change join (x ∘ left n 1) (fun _ : Fin 1 => x (right n 1 0)) = x
    rw [hr, join_split]

/-- The same native matrix in first-factor/output notation. -/
def lastWireMatrix {n : ℕ} (U : QMatrix (n+1)) : BipartiteMatrix (Bits n) :=
  U.submatrix (lastWireEquiv n) (lastWireEquiv n)

/-- Reindexing preserves actual unitarity without adding the permutation as
an extra native gate. -/
theorem lastWireMatrix_unitary {n : ℕ} (U : QMatrix (n+1)) (hU : U*U.conjTranspose = 1) :
    lastWireMatrix U * (lastWireMatrix U).conjTranspose = 1 := by
  rw [show (lastWireMatrix U).conjTranspose = lastWireMatrix U.conjTranspose by rfl]
  rw [show lastWireMatrix U * lastWireMatrix U.conjTranspose = lastWireMatrix (U*U.conjTranspose) by
    exact Matrix.submatrix_mul_equiv U U.conjTranspose (lastWireEquiv n) (lastWireEquiv n) (lastWireEquiv n)]
  simp [hU, lastWireMatrix]

/-- A computational unary input in the same normalized representative. -/
def computationalUnaryState (b : Bool) : UnaryState :=
  fun x _ => if x 0 = b then 1 else 0

theorem computationalUnaryState_available (G : Library) (b : Bool) :
    computationalUnaryState b ∈ rectangularClosure G 0 1 := by
  have h := rectangular_actual_mem (LiveWireNetwork.prepare G (fun _ : Fin 1 => b))
  convert h using 1
  ext x z
  have he : x = (fun _ => b) ↔ x 0 = b := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; exact (congrArg x (Subsingleton.elim i 0)).trans h
  simp [computationalUnaryState, LiveWireNetwork.prepare_matrix, he]

/-- A distinguished computational input and independent affine ancillas. -/
def affineInputState {n : ℕ} (b : Bool) (x : Fin n → ℂ) : Matrix (Bits (n+1)) (Bits 0) ℂ :=
  fun y _ => (if y (right n 1 0) = b then 1 else 0) * affineTensor x (y ∘ left n 1)

theorem affineInputState_product {n : ℕ} (b : Bool) (x : Fin n → ℂ) :
    affineInputState b x = productClosureState
      (Fin.lastCases (computationalUnaryState b) (fun i => affineUnaryState (x i))) := by
  ext y z
  simp only [productClosureState, Fin.prod_univ_castSucc, Fin.lastCases_castSucc,
    Fin.lastCases_last, affineUnaryState, computationalUnaryState, affineInputState, affineTensor]
  simp only [left, right, Function.comp_def]
  exact mul_comm _ _

theorem affineInputState_available {G : Library} {n : ℕ} (b : Bool) (x : Fin n → ℂ)
    (hx : ∀ i, x i ∈ affineClosureRays G) : affineInputState b x ∈ rectangularClosure G 0 (n+1) := by
  rw [affineInputState_product]
  apply productClosureState_available
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.lastCases_last] using computationalUnaryState_available G b
  · simpa only [Fin.lastCases_castSucc, affineClosureRays, Set.mem_ofPred_eq] using hx j

/-- The directed branch is the actual product-input matrix product, in the
same last-wire output order used by the physical transition constructor. -/
theorem branchVector_affineInput {n : ℕ} (U : QMatrix (n+1)) (b : Bool) (x : Fin n → ℂ) :
    bipartiteState (branchVector (lastWireMatrix U) b (affineTensor x)) = U * affineInputState b x := by
  ext y z
  simp only [Matrix.mul_apply, affineInputState]
  rw [sum_bits_join]
  simp only [join_left, unary_sum]
  have hy : Fin.append (y ∘ left n 1) (fun _ : Fin 1 => y (Fin.natAdd n 0)) = y :=
    (lastWireEquiv n).apply_symm_apply y
  cases b <;>
    simp [bipartiteState, branchVector, lastWireMatrix, lastWireEquiv, Matrix.submatrix,
      Matrix.of_apply, join, right, hy]

/-- All independently chosen closure-valued affine product branches are
available as genuine forward preparation limits. -/
theorem branchVector_affine_available {G : Library} {n : ℕ} (U : QMatrix (n+1))
    (hU : U ∈ rectangularClosure G (n+1) (n+1)) (b : Bool) (x : Fin n → ℂ)
    (hx : ∀ i, x i ∈ affineClosureRays G) :
    bipartiteState (branchVector (lastWireMatrix U) b (affineTensor x)) ∈
      rectangularClosure G 0 (n+1) := by
  rw [branchVector_affineInput]
  exact rectangular_mul hU (affineInputState_available b x hx)

/-- Every nonvertical available ray has its affine representative in the
same scalar-saturated forward closure. -/
theorem affine_normalization_available {G : Library} (v : UnaryState)
    (hv : v ∈ rectangularClosure G 0 1) (h0 : (coordinates v).1 ≠ 0) :
    (coordinates v).2 / (coordinates v).1 ∈ affineClosureRays G := by
  have h := rectangular_smul hv ((coordinates v).1)⁻¹ (inv_ne_zero h0)
  change affineUnaryState ((coordinates v).2 / (coordinates v).1) ∈ rectangularClosure G 0 1
  convert h using 1
  ext y z
  have hy : y = fun _ => y 0 := funext (fun i => congrArg y (Subsingleton.elim i 0))
  have hz : z = Fin.elim0 := Subsingleton.elim _ _
  rw [hy, hz]
  change v (fun _ => false) Fin.elim0 ≠ 0 at h0
  cases y 0 <;> simp [affineUnaryState, coordinates, Matrix.smul_apply, smul_eq_mul,
    h0, div_eq_mul_inv, mul_comm]

/-- A filter plus forward coherence supplies the infinite affine boundary
set required by the polynomial line proof. -/
theorem filter_coherence_infinite_affine_closure_rays {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence) :
    (affineClosureRays G).Infinite := by
  by_contra hn
  have hf : (affineClosureRays G).Finite := Set.not_infinite.mp hn
  apply (filter_coherence_infinite_forward_rays hfilter hcoh).not_finite
  apply ((Set.finite_singleton (none : Option ℂ)).union (hf.image some)).subset
  rintro q ⟨v, ⟨hv, _⟩, rfl⟩
  by_cases h0 : (coordinates v).1 = 0
  · exact Or.inl (by simp [ProjectiveGrid.chart, h0])
  · apply Or.inr
    refine ⟨(coordinates v).2 / (coordinates v).1, ?_, ?_⟩
    · apply affine_normalization_available v ?_ h0
      apply closure_mono ?_ hv
      rintro _ ⟨T,rfl⟩
      exact ⟨T,1,one_ne_zero,by simp⟩
    · simp [ProjectiveGrid.chart, h0]

/-- The two polynomial boundary blocks multiply without complex conjugation;
the conjugate physical bra coordinates are inserted independently below. -/
theorem affineBoundaryMatrix_factor {n : ℕ} (x : Bool × Fin n → ℂ) (s t : Bits n) :
    affineBoundaryMatrix x s t = affineTensor (fun i => x (false,i)) s *
      affineTensor (fun i => x (true,i)) t := by
  simp only [affineBoundaryMatrix, affineTensor, Fintype.prod_prod_type,
    Fintype.prod_bool, boundaryPairEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
  exact mul_comm _ _

theorem affineTensor_star {n : ℕ} (x : Fin n → ℂ) (s : Bits n) :
    affineTensor (fun i => star (x i)) s = star (affineTensor x s) := by
  simp only [affineTensor, star_prod]
  apply Finset.prod_congr rfl
  intro i hi
  cases s i <;> simp

/-- Exactly those independently conjugated bra coordinates whose underlying
rays are available. No closure under complex conjugation is assumed. -/
def directedAffineGrid (G : Library) {n : ℕ} (i : Bool × Fin n) : Set ℂ :=
  if i.1 then star '' affineClosureRays G else affineClosureRays G

/-- Physical transitions for arbitrary independently selected ket/bra
product rays, with a literal native unitary circuit between them. -/
theorem affine_transition_available {G : Library} {n : ℕ} (U : QMatrix (n+1))
    (hU : U ∈ rectangularClosure G (n+1) (n+1)) (x : Bool × Fin n → ℂ)
    (hket : ∀ i, x (false,i) ∈ affineClosureRays G)
    (hbra : ∀ i, star (x (true,i)) ∈ affineClosureRays G) :
    wireUnary (transitionFamily (lastWireMatrix U) (affineBoundaryMatrix x)) ∈
      PhysicalFlowClosure.physicalClosure G 1 := by
  have hs := branchVector_affine_available U hU false (fun i => x (false,i)) hket
  have ht := branchVector_affine_available U hU true (fun i => star (x (true,i))) hbra
  have h := transition_available hs ht
  convert h using 1
  ext y z
  have hy : y = fun _ => y 0 := funext (fun i => congrArg y (Subsingleton.elim i 0))
  have hz : z = fun _ => z 0 := funext (fun i => congrArg z (Subsingleton.elim i 0))
  rw [hy, hz]
  change transitionFamily (lastWireMatrix U) (affineBoundaryMatrix x) (y 0) (z 0) = _
  rw [← transitionFamily_physical_coefficients]
  congr 2
  ext s t
  rw [affineBoundaryMatrix_factor, affineTensor_star, star_star]

/-- The two boundary halves are independently infinite. Conjugation is only
used on bra coordinates, not postulated as a physically available operation. -/
theorem directedAffineGrid_infinite {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence) {n : ℕ}
    (i : Bool × Fin n) : (directedAffineGrid G i).Infinite := by
  have h := filter_coherence_infinite_affine_closure_rays hfilter hcoh
  rcases i with ⟨b,i⟩
  cases b
  · exact h
  · exact h.image (fun z _ w _ he => by simpa using congrArg star he)

/-- The original filter/coherence hypotheses discharge the independent
physical grid required for the finite-orthogonal-ray transition restriction.
The hypotheses specify a finite set of orthogonal rays and a three-ray frame. -/
theorem coherent_transition_nilpotent_line {G : Library} {n : ℕ}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (hf : (orthogonalRaySet G).Finite)
    (v : Fin 3 → UnaryState) (hv : ∀ i, OrthogonalClosureState G (v i))
    (hd : Pairwise (fun i j => ProjectiveGrid.DistinctRays (coordinates (v i)) (coordinates (v j))))
    (U : QMatrix (n+1)) (hU : U * U.conjTranspose = 1)
    (hphysical : U ∈ rectangularClosure G (n+1) (n+1)) :
    (∀ B : Matrix (Bits n) (Bits n) ℂ, transitionFamily (lastWireMatrix U) B = 0) ∨
      ∃ A : Matrix Bool Bool ℂ, A ≠ 0 ∧ A*A = 0 ∧
        ∀ B : Matrix (Bits n) (Bits n) ℂ,
          ∃ c : ℂ, transitionFamily (lastWireMatrix U) B = c • A := by
  apply transitionFamily_nilpotent_line_of_finite_orthogonal_rays hf v hv hd
    (lastWireMatrix U) (lastWireMatrix_unitary U hU) (directedAffineGrid G)
    (directedAffineGrid_infinite hfilter hcoh)
  intro x hx
  apply affine_transition_available U hphysical x
  · intro i
    exact hx (false,i)
  · intro i
    have hi := hx (true,i)
    change x (true,i) ∈ star '' affineClosureRays G at hi
    obtain ⟨z,hz,he⟩ := hi
    simpa only [← he, star_star] using hz

/-- Under the same finite-Q case hypotheses, any two ancillary transitions
annihilate each other. Unlike a separate square-zero assumption, this holds
uniformly for different arbitrary ancillary operators. -/
theorem coherent_transition_products_zero {G : Library} {n : ℕ}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (hf : (orthogonalRaySet G).Finite)
    (v : Fin 3 → UnaryState) (hv : ∀ i, OrthogonalClosureState G (v i))
    (hd : Pairwise (fun i j => ProjectiveGrid.DistinctRays (coordinates (v i)) (coordinates (v j))))
    (U : QMatrix (n+1)) (hU : U * U.conjTranspose = 1)
    (hphysical : U ∈ rectangularClosure G (n+1) (n+1))
    (B C : Matrix (Bits n) (Bits n) ℂ) :
    transitionFamily (lastWireMatrix U) B * transitionFamily (lastWireMatrix U) C = 0 := by
  rcases coherent_transition_nilpotent_line hfilter hcoh hf v hv hd U hU hphysical with hz | ⟨A,_,hAA,hline⟩
  · rw [hz B, Matrix.zero_mul]
  · obtain ⟨b,hb⟩ := hline B
    obtain ⟨c,hc⟩ := hline C
    rw [hb,hc,Matrix.smul_mul,Matrix.mul_smul,hAA,smul_zero,smul_zero]

end AmplitudeNorm.CoherentControlRecovery
