import AmplitudeNorm.CompactUnaryOrthogonal
import Mathlib.LinearAlgebra.Matrix.Rank

/-! An actual acyclic marginal gadget: prepare the state beside the open input,
then apply its adjoint effect to the other state outputs and that input. The
retained state output bypasses the effect. Thus no partial trace is a primitive. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open CircuitTensor LiveWireNetwork
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

def joinEquiv (n m : ℕ) : (Bits n × Bits m) ≃ Bits (n + m) where
  toFun p := join p.1 p.2
  invFun x := (x ∘ left n m, x ∘ right n m)
  left_inv p := by simp
  right_inv x := join_split x

theorem sum_bits_join {n m : ℕ} (f : Bits (n + m) → ℂ) :
    ∑ x, f x = ∑ y : Bits n, ∑ z : Bits m, f (join y z) := by
  rw [← (joinEquiv n m).sum_comp, Fintype.sum_prod_type]
  rfl

def swapLast (n : ℕ) : Equiv.Perm (Fin ((n + 1) + 1)) :=
  Equiv.swap (left (n + 1) 1 (right n 1 0)) (right (n + 1) 1 0)

theorem swapLast_join {n : ℕ} (z : Bits n) (u v : Bits 1) :
    join (join z u) v ∘ swapLast n = join (join z v) u := by
  apply bits_ext
  · apply bits_ext
    · funext i
      have h₁ : left (n+1) 1 (left n 1 i) ≠ left (n+1) 1 (right n 1 0) := by
        intro h
        have hh := congrArg Fin.val h
        simp [left, right] at hh
        omega
      have h₂ : left (n+1) 1 (left n 1 i) ≠ right (n+1) 1 0 := by
        intro h
        have hh := congrArg Fin.val h
        simp [left, right] at hh
        omega
      simp only [Function.comp_apply, swapLast, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      simp [join, left]
    · funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp only [Function.comp_apply, swapLast, Equiv.swap_apply_left]
      simp [join, left, right]
  · funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp only [Function.comp_apply, swapLast, Equiv.swap_apply_right]
    simp [join, left, right]

@[simp] theorem join_empty_left (z : Bits 0) (x : Bits 1) : join z x = x := by
  ext i
  fin_cases i
  rfl

/-- Actual state preparation, then a disjoint identity bypass. -/
theorem tensor_state_identity {G : Library} {n : ℕ} (S : Gadget G 0 n)
    (y : Bits n) (v x : Bits 1) :
    (GadgetTensor.tensor S (GadgetNetwork.identity G 1)).matrix (join y v) x =
      S.matrix y Fin.elim0 * (1 : QMatrix 1) v x := by
  simpa only [join_empty_left, GadgetNetwork.identity_matrix] using
    GadgetTensor.tensor_matrix_join S (GadgetNetwork.identity G 1) Fin.elim0 y x v

theorem tensor_effect_identity {G : Library} {n : ℕ} (S : Gadget G n 0)
    (z : Bits n) (y x : Bits 1) :
    (GadgetTensor.tensor S (GadgetNetwork.identity G 1)).matrix y (join z x) =
      S.matrix Fin.elim0 z * (1 : QMatrix 1) y x := by
  simpa only [join_empty_left, GadgetNetwork.identity_matrix] using
    GadgetTensor.tensor_matrix_join S (GadgetNetwork.identity G 1) z Fin.elim0 x y

/-- The bypass ensures the contraction has no directed cycle. Boundary wire
reindexing is legal routing, and does not require a native SWAP gate. -/
def marginalGadget {G : Library} {n : ℕ} (S : Gadget (DaggerLibrary.library G) 0 (n+1)) :
    Gadget (DaggerLibrary.library G) 1 1 :=
  GadgetComposition.compose
    (GadgetTensor.tensor S (GadgetNetwork.identity _ 1))
    (reindex (GadgetTensor.tensor (DaggerLibrary.daggerGadget S) (GadgetNetwork.identity _ 1))
      (swapLast n) (Equiv.refl _))

/-- Independent ordinary reduced-density matrix on the final output. -/
def marginalMatrix {n : ℕ} (s : Bits (n+1) → ℂ) : QMatrix 1 :=
  fun y x => ∑ z : Bits n, s (join z y) * star (s (join z x))

/-- The reduced matrix is realized by the displayed actual acyclic gadget. -/
theorem marginalGadget_matrix {G : Library} {n : ℕ}
    (S : Gadget (DaggerLibrary.library G) 0 (n+1)) :
    (marginalGadget S).matrix = marginalMatrix (fun y => S.matrix y Fin.elim0) := by
  classical
  rw [marginalGadget, GadgetComposition.compose_matrix]
  ext y x
  rw [Matrix.mul_apply, sum_bits_join]
  simp_rw [sum_bits_join (n := n) (m := 1)]
  simp only [reindex_matrix, Equiv.coe_refl, Function.comp_id, swapLast_join,
    tensor_state_identity, tensor_effect_identity, DaggerLibrary.daggerGadget_matrix,
    Matrix.conjTranspose_apply, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [marginalMatrix]
  apply Finset.sum_congr rfl
  intro z hz
  simp [mul_comm]

/-- Coefficient flattening is used only to prove positivity, never as a
physical operation changing output ports to inputs. -/
def marginalFlatten {n : ℕ} (s : Bits (n+1) → ℂ) : Matrix (Bits 1) (Bits n) ℂ :=
  fun y z => s (join z y)

theorem marginalMatrix_eq_gram {n : ℕ} (s : Bits (n+1) → ℂ) :
    marginalMatrix s = marginalFlatten s * (marginalFlatten s).conjTranspose := rfl

theorem marginalMatrix_positive {n : ℕ} (s : Bits (n+1) → ℂ) :
    (marginalMatrix s).PosSemidef := by
  rw [marginalMatrix_eq_gram]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem marginalMatrix_ne_zero {n : ℕ} (s : Bits (n+1) → ℂ) (hs : s ≠ 0) :
    marginalMatrix s ≠ 0 := by
  rw [marginalMatrix_eq_gram]
  intro h
  have hf := Matrix.self_mul_conjTranspose_eq_zero.mp h
  apply hs
  funext x
  have he := congrArg (fun A : Matrix (Bits 1) (Bits n) ℂ =>
    A (x ∘ right n 1) (x ∘ left n 1)) hf
  simpa only [marginalFlatten, join_split, Matrix.zero_apply, Pi.zero_apply] using he

theorem unary_rank_pos (M : QMatrix 1) (hn : M ≠ 0) : 0 < M.rank := by
  by_contra h
  have hr : M.rank = 0 := by omega
  have hz : M.mulVecLin = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr)
  apply hn
  apply Matrix.ext_of_mulVec_single
  intro i
  have he := congrArg (fun f : (Bits 1 → ℂ) →ₗ[ℂ] (Bits 1 → ℂ) => f (Pi.single i 1)) hz
  simpa only [Matrix.mulVecLin_apply, LinearMap.zero_apply, Matrix.zero_mulVec] using he

theorem unary_rank_one_of_singular (M : QMatrix 1) (hn : M ≠ 0) (hd : M.det = 0) :
    M.rank = 1 := by
  have hpos := unary_rank_pos M hn
  have hle : M.rank ≤ 2 := by simpa [Bits] using Matrix.rank_le_card_width M
  have hne : M.rank ≠ 2 := by
    intro he
    have hf : Module.finrank ℂ (LinearMap.range M.mulVecLin) =
        Module.finrank ℂ (Bits 1 → ℂ) := by simpa [Bits, Matrix.rank] using he
    have ht := Submodule.eq_top_of_finrank_eq hf
    have hu : IsUnit M := Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp ht)
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hu
    exact (isUnit_iff_ne_zero.mp hdet) hd
  omega

/-- Every nonzero actual pure state's marginal on the final output has rank
one or is a positive scalar identity, derived from forward no-filter alone. -/
theorem marginal_rigidity {G : Library} (hG : ¬ G.HasUnaryFilter) {n : ℕ}
    (S : Gadget (DaggerLibrary.library G) 0 (n+1)) (hS : S.matrix ≠ 0) :
    let ρ := marginalMatrix (fun y => S.matrix y Fin.elim0)
    ρ.rank = 1 ∨ ∃ c : ℝ, 0 < c ∧ ρ = (c : ℂ) • 1 := by
  dsimp only
  have hs : (fun y => S.matrix y Fin.elim0) ≠ 0 := by
    intro h
    apply hS
    ext y z
    have hz : z = Fin.elim0 := Subsingleton.elim _ _
    simpa only [hz, Pi.zero_apply, Matrix.zero_apply] using congrFun h y
  let ρ := marginalMatrix (fun y => S.matrix y Fin.elim0)
  by_cases hd : ρ.det = 0
  · exact Or.inl (unary_rank_one_of_singular ρ (marginalMatrix_ne_zero _ hs) hd)
  · apply Or.inr
    have hp : (marginalGadget S).matrix.PosSemidef := by
      rw [marginalGadget_matrix]
      exact marginalMatrix_positive _
    have hd' : (marginalGadget S).matrix.det ≠ 0 := by
      simpa only [marginalGadget_matrix] using hd
    simpa only [marginalGadget_matrix] using dagger_positive_scalar hG (marginalGadget S) hp hd'

/-- In particular a full-rank available pair has equal Schmidt weights. -/
theorem entangled_pair_maximally_mixed {G : Library} (hG : ¬ G.HasUnaryFilter)
    (S : Gadget (DaggerLibrary.library G) 0 2)
    (hd : (marginalFlatten (fun y => S.matrix y Fin.elim0)).det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ marginalMatrix (fun y => S.matrix y Fin.elim0) = (c : ℂ) • 1 := by
  have hdet : (marginalGadget S).matrix.det ≠ 0 := by
    rw [marginalGadget_matrix, marginalMatrix_eq_gram, Matrix.det_mul, Matrix.det_conjTranspose]
    exact mul_ne_zero hd (star_ne_zero.mpr hd)
  apply dagger_positive_scalar hG (marginalGadget S) ?_ hdet |>.imp (fun c h => ?_)
  · rw [marginalGadget_matrix]
    exact marginalMatrix_positive _
  · simpa only [marginalGadget_matrix] using h

/-- Trace equals the squared norm of the original, unnormalized state. -/
theorem marginal_trace {n : ℕ} (s : Bits (n+1) → ℂ) :
    (marginalMatrix s).trace = ((∑ y, Complex.normSq (s y) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum, sum_bits_join]
  simp only [Matrix.trace, Matrix.diag_apply, marginalMatrix]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro y hy
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [Complex.star_def, mul_comm]

/-- The normalized full-rank alternative is exactly the maximally mixed state. -/
theorem normalized_marginal_rigidity {G : Library} (hG : ¬ G.HasUnaryFilter) {n : ℕ}
    (S : Gadget (DaggerLibrary.library G) 0 (n+1))
    (hnorm : IsNormalized (fun y => S.matrix y Fin.elim0)) :
    let ρ := marginalMatrix (fun y => S.matrix y Fin.elim0)
    ρ.rank = 1 ∨ ρ = ((1 / 2 : ℝ) : ℂ) • 1 := by
  dsimp only
  have hS : S.matrix ≠ 0 := by
    intro h
    have hz : (∑ y, Complex.normSq (S.matrix y Fin.elim0)) = 0 := by simp [h]
    exact zero_ne_one (hz.symm.trans hnorm)
  rcases marginal_rigidity hG S hS with hr | ⟨c, hc, he⟩
  · exact Or.inl hr
  · apply Or.inr
    have ht := marginal_trace (fun y => S.matrix y Fin.elim0)
    rw [he, Matrix.trace_smul, Matrix.trace_one] at ht
    have hn : ∑ y, Complex.normSq (S.matrix y Fin.elim0) = 1 := hnorm
    rw [hn] at ht
    have hce : c = 1/2 := by
      have hh := congrArg Complex.re ht
      norm_num [Bits] at hh
      linarith
    simpa only [hce] using he

/-- Move any chosen output to the final coordinate by boundary relabeling only. -/
def stateAt {G : Library} {n : ℕ} (S : Gadget G 0 (n+1)) (j : Fin (n+1)) :
    Gadget G 0 (n+1) :=
  reindex S (Equiv.refl _) (Equiv.swap j (Fin.last n))

theorem stateAt_ne_zero {G : Library} {n : ℕ} (S : Gadget G 0 (n+1))
    (j : Fin (n+1)) (hS : S.matrix ≠ 0) : (stateAt S j).matrix ≠ 0 := by
  intro hz
  apply hS
  ext y z
  have he := congrArg (fun A : Matrix (Bits (n+1)) (Bits 0) ℂ =>
    A (y ∘ Equiv.swap j (Fin.last n)) z) hz
  simpa only [stateAt, reindex_matrix, Matrix.zero_apply, Equiv.coe_refl,
    Function.comp_id, Function.comp_def, Equiv.swap_apply_self, id_eq] using he

/-- Every selected one-qubit marginal has the rank-one/scalar-identity
alternative. Arbitrary ordered placements are respected throughout. -/
theorem marginal_rigidity_at {G : Library} (hG : ¬ G.HasUnaryFilter) {n : ℕ}
    (S : Gadget (DaggerLibrary.library G) 0 (n+1)) (hS : S.matrix ≠ 0)
    (j : Fin (n+1)) :
    let ρ := marginalMatrix (fun y => S.matrix (y ∘ Equiv.swap j (Fin.last n)) Fin.elim0)
    ρ.rank = 1 ∨ ∃ c : ℝ, 0 < c ∧ ρ = (c : ℂ) • 1 := by
  simpa only [stateAt, reindex_matrix, Equiv.coe_refl, Function.comp_id] using
    marginal_rigidity hG (stateAt S j) (stateAt_ne_zero S j hS)

end AmplitudeNorm.CompactUnary
