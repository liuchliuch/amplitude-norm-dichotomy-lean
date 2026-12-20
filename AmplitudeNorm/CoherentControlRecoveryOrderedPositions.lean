import AmplitudeNorm.CoherentControlRecoveryMonomial
import AmplitudeNorm.PhysicalOddExistence

/-! Independent boundary reindexing is realized by legal ordered ports, not
by admitting SWAP or a mathematical frame as a gate. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentControl CompactUnary CircuitTensor

def wireBits {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Bits n) where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def orderedReindex {m n : ℕ} (e : Equiv.Perm (Fin n)) (f : Equiv.Perm (Fin m))
    (M : Matrix (Bits n) (Bits m) ℂ) : Matrix (Bits n) (Bits m) ℂ :=
  M.submatrix (wireBits e) (wireBits f)

theorem orderedReindex_available {G : Library} {m n : ℕ}
    (e : Equiv.Perm (Fin n)) (f : Equiv.Perm (Fin m))
    (M : Matrix (Bits n) (Bits m) ℂ) (hm : M ∈ rectangularClosure G m n) :
    orderedReindex e f M ∈ rectangularClosure G m n := by
  have hc : Continuous (orderedReindex e f) := by
    unfold orderedReindex
    fun_prop
  have h := image_closure_subset_closure_image hc (Set.mem_image_of_mem _ hm)
  apply closure_mono ?_ h
  rintro N ⟨A,⟨T,c,hc,rfl⟩,rfl⟩
  refine ⟨LiveWireNetwork.reindex T f e,c,hc,?_⟩
  ext y x
  simp only [orderedReindex, Matrix.submatrix_apply, Matrix.smul_apply,
    LiveWireNetwork.reindex_matrix, wireBits, Equiv.coe_fn_mk]

theorem orderedReindex_unitary {n : ℕ} (e f : Equiv.Perm (Fin n))
    (U : QMatrix n) (hU : U * U.conjTranspose = 1) :
    orderedReindex e f U * (orderedReindex e f U).conjTranspose = 1 := by
  change U.submatrix (wireBits e) (wireBits f) *
    U.conjTranspose.submatrix (wireBits f) (wireBits e) = 1
  rw [Matrix.submatrix_mul_equiv, hU]
  simp

/-- Product coordinates with an arbitrary distinguished physical wire. -/
def splitAt {n : ℕ} (i : Fin (n+1)) : (Bool × Bits n) ≃ Bits (n+1) :=
  (lastWireEquiv n).trans (wireBits (Equiv.swap i (Fin.last n)))

theorem splitAt_bit {n : ℕ} (i : Fin (n+1)) (x : Bool × Bits n) :
    splitAt i x i = x.1 := by
  simp only [splitAt, Equiv.trans_apply, wireBits, Equiv.coe_fn_mk,
    Function.comp_apply, Equiv.swap_apply_left, lastWireEquiv]
  exact congrFun (join_right x.2 (fun _ : Fin 1 => x.1)) 0

theorem splitAt_symm_bit {n : ℕ} (i : Fin (n+1)) (x : Bits (n+1)) :
    ((splitAt i).symm x).1 = x i := by
  have h := splitAt_bit i ((splitAt i).symm x)
  simpa only [Equiv.apply_symm_apply] using h.symm

/-- Exact operator covariance with independently selected output/input
coordinates. Neither equivalence is asserted to be a physical operation. -/
theorem transported_splitAt {n : ℕ} (U : QMatrix (n+1)) (i j : Fin (n+1)) :
    transportedUnit (U.submatrix (splitAt j) (splitAt i)) true true =
      (U.conjTranspose * bitProjector j * U).submatrix (splitAt i) (splitAt i) := by
  have hP : localMatrixUnit (α := Bits n) true true =
      (bitProjector j).submatrix (splitAt j) (splitAt j) := by
    ext ⟨a,x⟩ ⟨b,y⟩
    simp only [localMatrixUnit, Matrix.kronecker_apply, Matrix.single,
      bitProjector, Matrix.submatrix_apply, Matrix.diagonal_apply,
      (splitAt j).injective.eq_iff, Prod.mk.injEq, splitAt_bit, Matrix.one_apply]
    cases a <;> cases b <;> simp [eq_comm, Matrix.one_apply]
  rw [transportedUnit,hP]
  change U.conjTranspose.submatrix (splitAt i) (splitAt j) *
    (bitProjector j).submatrix (splitAt j) (splitAt j) *
    U.submatrix (splitAt j) (splitAt i) = _
  rw [Matrix.submatrix_mul_equiv U.conjTranspose (bitProjector j)
    (splitAt i) (splitAt j) (splitAt j)]
  exact Matrix.submatrix_mul_equiv _ _ (splitAt i) (splitAt j) (splitAt i)

/-- Independent physical port reindexing supplies the previously proved
last-wire block restriction at any ordered pair of input/output positions. -/
theorem two_ray_arbitrary_projector_blockDiagonal {G : Library} {n : ℕ}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (hQ : ∀ q ∈ orthogonalRaySet G, q = none ∨ q = some 0)
    (U : QMatrix (n+1)) (hU : U * U.conjTranspose = 1)
    (hu : U ∈ rectangularClosure G (n+1) (n+1)) (i j : Fin (n+1)) :
    InputBlockDiagonal ((U.conjTranspose * bitProjector j * U).submatrix
      (splitAt i) (splitAt i)) := by
  let e := Equiv.swap j (Fin.last n)
  let f := Equiv.swap i (Fin.last n)
  have h := two_ray_transported_projectors_blockDiagonal hfilter hcoh hQ
    (orderedReindex e f U) (orderedReindex_unitary e f U hU)
    (orderedReindex_available e f U hu) true
  change InputBlockDiagonal (transportedUnit
    (U.submatrix (splitAt j) (splitAt i)) true true) at h
  rwa [transported_splitAt] at h

/-- The two-ray condition forces every transported computational projector to
be fully diagonal, by separating any distinct computational input strings. -/
theorem two_ray_transported_projectors_diagonal {G : Library} {n : ℕ}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (hQ : ∀ q ∈ orthogonalRaySet G, q = none ∨ q = some 0)
    (U : QMatrix n) (hU : U * U.conjTranspose = 1)
    (hu : U ∈ rectangularClosure G n n) (j : Fin n) :
    (U.conjTranspose * bitProjector j * U).IsDiag := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    intro x y hxy
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hn
      push Not at hn
      exact hxy (funext hn)
    have h := two_ray_arbitrary_projector_blockDiagonal hfilter hcoh hQ U hU hu i j
    let a := (splitAt i).symm x
    let b := (splitAt i).symm y
    have hab : a.1 ≠ b.1 := by
      simpa only [a,b,splitAt_symm_bit] using hi
    have hx : splitAt i a = x := (splitAt i).apply_symm_apply x
    have hy : splitAt i b = y := (splitAt i).apply_symm_apply y
    rw [← hx,← hy]
    change ((U.conjTranspose * bitProjector j * U).submatrix
      (splitAt i) (splitAt i)) a b = 0
    obtain ⟨a,as⟩ := a
    obtain ⟨b,bs⟩ := b
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact h.1 as bs
    · exact h.2 as bs
    · exact (hab rfl).elim

/-- The two-computational-ray case forces every physically available unitary
to be monomial, including arbitrary native circuits. -/
theorem two_ray_unitary_monomial {G : Library} {n : ℕ}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (hQ : ∀ q ∈ orthogonalRaySet G, q = none ∨ q = some 0)
    (U : QMatrix n) (hU : U * U.conjTranspose = 1)
    (hu : U ∈ rectangularClosure G n n) : IsMonomial U :=
  monomial_of_transported_projectors_diagonal U hU
    (two_ray_transported_projectors_diagonal hfilter hcoh hQ U hU hu)

/-- A filter and forward coherence exclude the computational two-ray case
outright. The contradiction uses a genuinely nonmonomial native circuit
forced by the filter, not an added entangling or density hypothesis. -/
theorem coherent_orthogonal_ray_outside_computational {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence) :
    ∃ q ∈ orthogonalRaySet G, q ≠ none ∧ q ≠ some 0 := by
  by_contra hn
  have hQ : ∀ q ∈ orthogonalRaySet G, q = none ∨ q = some 0 := by
    intro q hq
    by_contra h
    push Not at h
    exact hn ⟨q,hq,h⟩
  obtain ⟨n,C,hC⟩ := PhysicalOddExistence.nonmonomial_circuit_of_filter hfilter
  apply hC
  apply two_ray_unitary_monomial hfilter hcoh hQ C.eval (CircuitUnitarity.circuit_right_unitary C)
  simpa only [FilteredCircuitProbabilities.circuitGadget_matrix] using
    rectangular_dagger_gadget_mem (FilteredCircuitProbabilities.circuitGadget C)

end AmplitudeNorm.CoherentControlRecovery
