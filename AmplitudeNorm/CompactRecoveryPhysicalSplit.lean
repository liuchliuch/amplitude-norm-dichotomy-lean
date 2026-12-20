import AmplitudeNorm.CompactRecoveryMixedSlices
import AmplitudeNorm.CompactUnaryMarginal

/-! Actual no-filter gadgets have orthogonal, equal-norm slices in the
full-rank marginal branch. The first bit is obtained by a literal boundary
permutation, not a physical frame gate or an assumed inverse. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer CompactUnary CircuitTensor LiveWireNetwork
variable {n : ℕ}

def rotateState (s : Bits (n+1) → ℂ) : Bits (n+1) → ℂ :=
  fun x => s (x ∘ finRotate (n+1))

theorem headSlice_rotateState (s : Bits (n+1) → ℂ) (b : Bool) (x : Bits n) :
    headSlice (rotateState s) b x = s (Fin.snoc x b) := by
  simp only [headSlice, rotateState, Fin.snoc_eq_cons_rotate]
  rfl

theorem marginal_entry_slice (s : Bits (n+1) → ℂ) (b c : Bool) :
    marginalMatrix s (fun _ => b) (fun _ => c) =
      overlap (headSlice (rotateState s) c) (headSlice (rotateState s) b) := by
  unfold marginalMatrix overlap dotProduct
  simp only [join, Fin.append_right_eq_snoc, Pi.star_apply, headSlice_rotateState]
  apply Finset.sum_congr rfl
  intro x hx
  exact mul_comm _ _

theorem overlap_self_mass (a : Bits n → ℂ) :
    overlap a a = ((∑ x, Complex.normSq (a x) : ℝ) : ℂ) := by
  unfold overlap dotProduct
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x hx
  exact Complex.normSq_eq_conj_mul_self.symm

/-- Exact slice conditions from the actual reduced-density matrix, with no
stabilizer or Pauli-axis assumption. -/
theorem mixed_marginal_slices (s : Bits (n+1) → ℂ)
    (h : marginalMatrix s = ((1/2 : ℝ) : ℂ) • 1) :
    (∀ b : Bool, ∑ x, Complex.normSq (headSlice (rotateState s) b x) = 1/2) ∧
    overlap (headSlice (rotateState s) false) (headSlice (rotateState s) true) = 0 := by
  constructor
  · intro b
    have he := congrArg (fun M : QMatrix 1 => M (fun _ => b) (fun _ => b)) h
    rw [marginal_entry_slice, overlap_self_mass] at he
    have hc : ((∑ x, Complex.normSq (headSlice (rotateState s) b x) : ℝ) : ℂ) =
        ((1/2 : ℝ) : ℂ) := by simpa using he
    exact_mod_cast hc
  · have he := congrArg (fun M : QMatrix 1 => M (fun _ => true) (fun _ => false)) h
    rw [marginal_entry_slice] at he
    have hne : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := by
      intro heq
      have := congrFun heq 0
      cases this
    simpa [Matrix.one_apply, hne] using he

/-- The full-rank actual no-filter branch supplies the precise half-norm and
orthogonality conditions needed by stabilizer superposition. -/
theorem actual_full_rank_slices {G : Library} (hG : ¬ G.HasUnaryFilter)
    (S : Gadget (DaggerLibrary.library G) 0 (n+1))
    (hn : IsNormalized (fun x => S.matrix x Fin.elim0))
    (hr : (marginalMatrix (fun x => S.matrix x Fin.elim0)).rank ≠ 1) :
    (∀ b : Bool, ∑ x, Complex.normSq
      (headSlice (rotateState (fun x => S.matrix x Fin.elim0)) b x) = 1/2) ∧
    overlap (headSlice (rotateState (fun x => S.matrix x Fin.elim0)) false)
      (headSlice (rotateState (fun x => S.matrix x Fin.elim0)) true) = 0 := by
  apply mixed_marginal_slices
  exact (normalized_marginal_rigidity hG S hn).resolve_left hr

/-- Scalar normalization is semantic; it does not add a scalar gate. -/
theorem marginal_smul (s : Bits (n+1) → ℂ) (d : ℂ) :
    marginalMatrix (d • s) = (Complex.normSq d : ℂ) • marginalMatrix s := by
  ext y x
  simp only [marginalMatrix, Pi.smul_apply, smul_eq_mul, star_mul,
    Matrix.smul_apply, Complex.normSq_eq_conj_mul_self]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [Complex.star_def]
  ring

/-- The physically prepared state need not already have unit norm. Any
normalized representative of its ray has the same exact mixed split. -/
theorem normalized_actual_ray_slices {G : Library} (hG : ¬ G.HasUnaryFilter)
    (S : Gadget (DaggerLibrary.library G) 0 (n+1)) (d : ℂ)
    (hn : IsNormalized (d • fun x => S.matrix x Fin.elim0))
    (hr : (marginalMatrix (fun x => S.matrix x Fin.elim0)).rank ≠ 1) :
    (∀ b : Bool, ∑ x, Complex.normSq
      (headSlice (rotateState (d • fun x => S.matrix x Fin.elim0)) b x) = 1/2) ∧
    overlap (headSlice (rotateState (d • fun x => S.matrix x Fin.elim0)) false)
      (headSlice (rotateState (d • fun x => S.matrix x Fin.elim0)) true) = 0 := by
  have hS : S.matrix ≠ 0 := by
    intro hz
    have hv : (d • fun x => S.matrix x Fin.elim0) = 0 := by
      funext x
      simp [hz]
    exact normalized_ne_zero hn hv
  obtain ⟨c, hc, he⟩ := (marginal_rigidity hG S hS).resolve_left hr
  have hm : marginalMatrix (d • fun x => S.matrix x Fin.elim0) =
      ((Complex.normSq d * c : ℝ) : ℂ) • 1 := by
    rw [marginal_smul, he, smul_smul, Complex.ofReal_mul]
  have ht := marginal_trace (d • fun x => S.matrix x Fin.elim0)
  rw [hm, Matrix.trace_smul, Matrix.trace_one, hn] at ht
  have hcoeff : Complex.normSq d * c = 1/2 := by
    have hh := congrArg Complex.re ht
    norm_num [Bits] at hh
    linarith
  apply mixed_marginal_slices
  simpa only [hcoeff] using hm

/-- Computational zero-slice preparation is an actual lower-arity gadget.
Rotation only changes legal boundary routing. -/
def rotateGadget {G : Library} (S : Gadget G 0 (n+1)) : Gadget G 0 (n+1) :=
  reindex S (Equiv.refl _) (finRotate (n+1))

@[simp] theorem rotateGadget_matrix {G : Library} (S : Gadget G 0 (n+1)) (x : Bits (n+1)) :
    (rotateGadget S).matrix x Fin.elim0 = rotateState (fun y => S.matrix y Fin.elim0) x := by
  simp [rotateGadget, reindex_matrix, rotateState]

@[simp] theorem actual_slice_matrix {G : Library} (S : Gadget G 0 (n+1)) (b : Bool)
    (x : Bits n) :
    (pinFirst (rotateGadget S) b).matrix x Fin.elim0 =
      headSlice (rotateState (fun y => S.matrix y Fin.elim0)) b x := by
  simp [pinFirst_matrix, headSlice]

end AmplitudeNorm.CompactRecovery
