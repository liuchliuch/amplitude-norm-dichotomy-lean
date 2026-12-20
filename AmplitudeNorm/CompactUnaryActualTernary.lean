import AmplitudeNorm.CompactUnaryTernaryTransport
import AmplitudeNorm.CompactUnaryTernaryRank
import AmplitudeNorm.CompactUnaryTernaryMinor

/-! Actual genuinely tripartite resource from a native entangler and five
available rays. The five-ray hypothesis remains explicit, exactly as in the
paper's ternary-resource lemma; coherence alone only supplies four rays. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open CircuitTensor CompactBoundary MvPolynomial StateTensorPolynomial TensorFactorMinor

/-- Any selected input can be the final live input in a boundary order. -/
theorem exists_single_order {n : ℕ} (k : Fin n) :
    ∃ p : ℕ, ∃ order : Fin (p+1) ≃ Fin n, order (right p 1 0) = k := by
  classical
  have hn : 1 ≤ n := by have := k.isLt; omega
  let p := n-1
  let e : Fin (p+1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
  let target : Fin 1 ↪ Fin n := ⟨fun _ => k, fun _ _ _ => Subsingleton.elim _ _⟩
  let source : Fin 1 ↪ Fin n := (right p 1).trans e.toEmbedding
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair source target source.injective target.injective
  exact ⟨p,e.trans σ,hσ 0⟩

/-- Simultaneous nonzero symbolic minors compile to one actual 1→2 gadget.
Each pin is one of the given actual states or its actual adjoint effect. -/
theorem actual_ternary_of_symbolic_minors {G : Library} {m n p r q : ℕ}
    (hq : 5 ≤ q) (F : Fin q → Gadget (DaggerLibrary.library G) 0 1)
    (hn : ∀ j, ProjectiveGrid.NonzeroRay (rayCoordinates (F j)))
    (hd : Pairwise (fun j k => ProjectiveGrid.DistinctRays (rayCoordinates (F j)) (rayCoordinates (F k))))
    (T : Gadget (DaggerLibrary.library G) m n)
    (inputOrder : Fin (p+1) ≃ Fin m) (outputOrder : Fin (r+2) ≃ Fin n)
    (hfirst : symbolicMinor (.inl (outputOrder (right r 2 0)) : Fin n ⊕ Fin m)
      (.inr (inputOrder (right p 1 0))) (by simp)
      (tensorPolynomial (ChoiInputSpecialization.choiTensor T.matrix)) ≠ 0)
    (hsecond : symbolicMinor (.inl (outputOrder (right r 2 1)) : Fin n ⊕ Fin m)
      (.inr (inputOrder (right p 1 0))) (by simp)
      (tensorPolynomial (ChoiInputSpecialization.choiTensor T.matrix)) ≠ 0) :
    ∃ C : Gadget (DaggerLibrary.library G) 1 2, ∃ d e : ℂ × ℂ,
      firstThirdMinor (gadgetTernaryCoefficients C) d ≠ 0 ∧
      secondThirdMinor (gadgetTernaryCoefficients C) e ≠ 0 := by
  let R : (Fin r ⊕ Fin p) → Fin q → ℂ × ℂ :=
    Sum.elim (fun _ j => conjugateRay (rayCoordinates (F j))) (fun _ j => rayCoordinates (F j))
  have hRn : ∀ i j, ProjectiveGrid.NonzeroRay (R i j) := by
    intro i j
    cases i
    · exact nonzeroRay_conjugate _ (hn j)
    · exact hn j
  have hRd : ∀ i, Pairwise (fun j k => ProjectiveGrid.DistinctRays (R i j) (R i k)) := by
    intro i j k hjk
    cases i
    · exact distinctRays_conjugate _ _ (hd hjk)
    · exact hd hjk
  obtain ⟨j,d,e,hj,hj'⟩ := exists_ternary_indexed_witness hq
    (ternaryTensor T inputOrder outputOrder)
    (ternaryFirstThird_symbolic_ne_zero T inputOrder outputOrder hfirst)
    (ternarySecondThird_symbolic_ne_zero T inputOrder outputOrder hsecond) R hRn hRd
  let P : Fin p → Gadget (DaggerLibrary.library G) 0 1 := fun i => F (j (.inr i))
  let Q : Fin r → Gadget (DaggerLibrary.library G) 0 1 := fun i => F (j (.inl i))
  have hc : gadgetTernaryCoefficients (ternaryContract T P Q inputOrder outputOrder) =
      ternaryContractCoefficients (ternaryTensor T inputOrder outputOrder) (fun i => R i (j i)) := by
    funext a b c
    rw [gadgetTernaryCoefficients, ternaryContract_homogeneous]
    congr 1
    funext i
    cases i <;> rfl
  refine ⟨ternaryContract T P Q inputOrder outputOrder,d,e,?_,?_⟩
  · rwa [hc]
  · rwa [hc]

/-- A genuine entangling unitary, five actual rays, and an actual full-rank
pair suffice for an actual state with all three one-port ranks equal to two. -/
theorem actual_tripartite_of_entangling_unitary {G : Library} {n q : ℕ}
    (hq : 5 ≤ q) (F : Fin q → Gadget (DaggerLibrary.library G) 0 1)
    (hn : ∀ j, ProjectiveGrid.NonzeroRay (rayCoordinates (F j)))
    (hd : Pairwise (fun j k => ProjectiveGrid.DistinctRays (rayCoordinates (F j)) (rayCoordinates (F k))))
    (T : Gadget (DaggerLibrary.library G) n n) (hT : ¬ IsProductPreserving T.matrix)
    (hl : T.matrix.conjTranspose * T.matrix = 1) (hr : T.matrix * T.matrix.conjTranspose = 1)
    (B : Gadget (DaggerLibrary.library G) 0 2)
    (hB : (marginalFlatten (fun y => B.matrix y Fin.elim0)).det ≠ 0) :
    ∃ S : Gadget (DaggerLibrary.library G) 0 3,
      (firstFlatten (stateTernaryCoefficients S)).rank = 2 ∧
      (secondFlatten (stateTernaryCoefficients S)).rank = 2 ∧
      (thirdFlatten (stateTernaryCoefficients S)).rank = 2 := by
  obtain ⟨i,j,k,hij,_,hfirst,hsecond⟩ := entangler_has_connected_triple T.matrix hT hl hr
  obtain ⟨r,outputOrder,hi,hj⟩ := exists_pair_order i j hij
  obtain ⟨p,inputOrder,hk⟩ := exists_single_order k
  subst i
  subst j
  subst k
  obtain ⟨C,d,e,hCd,hCe⟩ := actual_ternary_of_symbolic_minors hq F hn hd T inputOrder outputOrder
    hfirst hsecond
  exact ⟨attachPair C B,actual_attach_three_ranks C B d e hCd hCe hB⟩

/-- The ternary-resource lemma under its original compact coherent and
five-ray hypotheses. No extra symbolic-pencil or full-rank-resource assumption
is present: both are derived from the original native entangler. -/
theorem exists_actual_tripartite {G : Library} (hG : ¬ G.HasUnaryFilter)
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence)
    (F : Fin 5 → Gadget (DaggerLibrary.library G) 0 1)
    (hn : ∀ j, ProjectiveGrid.NonzeroRay (rayCoordinates (F j)))
    (hd : Pairwise (fun j k => ProjectiveGrid.DistinctRays (rayCoordinates (F j)) (rayCoordinates (F k))))
    (g : Fin G.gateCount) (hg : ¬ IsProductPreserving (G.matrix g)) :
    ∃ S : Gadget (DaggerLibrary.library G) 0 3,
      (firstFlatten (stateTernaryCoefficients S)).rank = 2 ∧
      (secondFlatten (stateTernaryCoefficients S)).rank = 2 ∧
      (thirdFlatten (stateTernaryCoefficients S)).rank = 2 := by
  obtain ⟨B,hB⟩ := exists_entangled_pair hG hcoh g hg
  let T := DaggerLibrary.embedGadget (nativeGadget G g)
  have ht : T.matrix = G.matrix g := by rw [DaggerLibrary.embedGadget_matrix, nativeGadget_matrix]
  refine actual_tripartite_of_entangling_unitary (by decide : 5 ≤ 5) F hn hd T ?_ ?_ ?_ B hB
  · rwa [ht]
  · rw [ht]; exact G.left_unitary g
  · rw [ht]; exact G.right_unitary g

end AmplitudeNorm.CompactUnary
