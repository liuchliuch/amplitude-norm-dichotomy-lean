import AmplitudeNorm.PhysicalWireRelabeling
import AmplitudeNorm.PhysicalExtraction

/-! Pure matrix identities for the shared-rail commutator construction.
No physical gate, compression, or adjoint closure is assumed in this module. -/
namespace AmplitudeNorm.SharedRailBracket

open CircuitTensor GadgetTensor
open scoped BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Tensor multiplication on the literal ordered bit coordinates. -/
theorem matrixTensor_mul {m n : ℕ} (A B : QMatrix m) (C D : QMatrix n) :
    matrixTensor A C * matrixTensor B D = matrixTensor (A*B) (C*D) := by
  classical
  ext y x
  rw [Matrix.mul_apply, ← (PhysicalExtraction.bitsEquiv m n).sum_comp]
  simp only [Fintype.sum_prod_type, PhysicalExtraction.bitsEquiv, matrixTensor,
    Equiv.coe_fn_mk, join_left, join_right, Matrix.mul_apply]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

@[simp] theorem matrixTensor_conjTranspose {m n : ℕ} (A : QMatrix m) (B : QMatrix n) :
    (matrixTensor A B).conjTranspose = matrixTensor A.conjTranspose B.conjTranspose := by
  ext y x
  simp [matrixTensor, Matrix.conjTranspose_apply]

@[simp] theorem matrixTensor_zero_left {m n : ℕ} (B : QMatrix n) :
    matrixTensor (0 : QMatrix m) B = 0 := by ext y x; simp [matrixTensor]

@[simp] theorem matrixTensor_zero_right {m n : ℕ} (A : QMatrix m) :
    matrixTensor A (0 : QMatrix n) = 0 := by ext y x; simp [matrixTensor]

theorem matrixTensor_sub_left {m n : ℕ} (A B : QMatrix m) (C : QMatrix n) :
    matrixTensor (A-B) C = matrixTensor A C - matrixTensor B C := by
  ext y x
  simp [matrixTensor,sub_mul]

theorem matrixTensor_sub_right {m n : ℕ} (A : QMatrix m) (B C : QMatrix n) :
    matrixTensor A (B-C) = matrixTensor A B - matrixTensor A C := by
  ext y x
  simp [matrixTensor,mul_sub]

@[simp] theorem matrixTensor_join {m n : ℕ} (A : QMatrix m) (B : QMatrix n)
    (y x : Bits m) (b a : Bits n) :
    matrixTensor A B (join y b) (join x a) = A y x * B b a := by
  simp [matrixTensor]

/-- The oriented single-wire matrix unit. -/
noncomputable def unaryRaise (v : Bool) : QMatrix 1 :=
  Matrix.single (fun _ => v) (fun _ => !v) 1

@[simp] theorem unaryRaise_conjTranspose (v : Bool) :
    (unaryRaise v).conjTranspose = unaryRaise (!v) := by
  simp [unaryRaise,Matrix.conjTranspose_single]

@[simp] theorem unaryRaise_square_zero (v : Bool) : unaryRaise v * unaryRaise v = 0 := by
  apply Matrix.single_mul_single_of_ne
  intro h
  have he := congrFun h 0
  cases v <;> simp at he

noncomputable def sharedLeft {n : ℕ} (v : Bool) (D : QMatrix n) : QMatrix (1+(n+1)) :=
  matrixTensor (unaryRaise v) (matrixTensor D 1)

noncomputable def sharedRight {n : ℕ} (v : Bool) (D : QMatrix n) : QMatrix (1+(n+1)) :=
  matrixTensor 1 (matrixTensor D (unaryRaise v))

/-- The two copies share precisely the `D` rails. Their separate active rails
survive, while the common block becomes its self-commutator. -/
theorem bracket_shared {n : ℕ} (v : Bool) (D : QMatrix n) :
    ⁅sharedLeft v D, (sharedRight v D).conjTranspose⁆ =
      matrixTensor (unaryRaise v)
        (matrixTensor (D * D.conjTranspose - D.conjTranspose * D) (unaryRaise (!v))) := by
  change sharedLeft v D * (sharedRight v D).conjTranspose -
    (sharedRight v D).conjTranspose * sharedLeft v D = _
  simp only [sharedLeft,sharedRight,matrixTensor_conjTranspose,Matrix.conjTranspose_one,
    unaryRaise_conjTranspose,matrixTensor_mul,Matrix.mul_one,Matrix.one_mul]
  rw [matrixTensor_sub_left,matrixTensor_sub_right]

/-- The shared-rail commutator is square-zero on the entire physical input space. -/
theorem bracket_shared_square_zero {n : ℕ} (v : Bool) (D : QMatrix n) :
    ⁅sharedLeft v D, (sharedRight v D).conjTranspose⁆ *
      ⁅sharedLeft v D, (sharedRight v D).conjTranspose⁆ = 0 := by
  rw [bracket_shared,matrixTensor_mul,unaryRaise_square_zero,matrixTensor_zero_left]

section SelfCommutator
variable {ι : Type*} [Fintype ι]

/-- The diagonal coefficient is a sum of squared moduli when the matching column vanishes. -/
theorem self_commutator_diagonal_of_zero_column (D : Matrix ι ι ℂ) (y : ι)
    (hcol : ∀ z, D z y = 0) :
    (D * D.conjTranspose - D.conjTranspose * D) y y =
      ((∑ z, Complex.normSq (D y z) : ℝ) : ℂ) := by
  simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,hcol,
    mul_zero,Finset.sum_const_zero,sub_zero]
  simp [Complex.mul_conj,Complex.ofReal_sum]

/-- A nonzero row and a zero column yield a strictly positive, hence nonzero,
computational diagonal of the self-commutator. -/
theorem self_commutator_diagonal_pos (D : Matrix ι ι ℂ) (y x : ι)
    (hentry : D y x ≠ 0) (hcol : ∀ z, D z y = 0) :
    ∃ r : ℝ, 0 < r ∧ (D * D.conjTranspose - D.conjTranspose * D) y y = (r : ℂ) := by
  refine ⟨∑ z, Complex.normSq (D y z), ?_, self_commutator_diagonal_of_zero_column D y hcol⟩
  apply Finset.sum_pos'
  · intro z hz
    exact Complex.normSq_nonneg _
  · exact ⟨x, Finset.mem_univ _, Complex.normSq_pos.mpr hentry⟩

end SelfCommutator

/-- The block obtained after removing a fixed oriented first rail. -/
noncomputable def firstSlice {n : ℕ} (v : Bool) (X : QMatrix (1+n)) : QMatrix n :=
  fun y x => X (join (fun _ => v) y) (join (fun _ => !v) x)

theorem oneBit_eq_const_iff (x : Bits 1) (v : Bool) :
    x = (fun _ => v) ↔ x 0 = v := by
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    funext i
    simpa only [Fin.eq_zero i] using h

/-- An isolated active first rail factors as one matrix unit and its remaining block. -/
theorem decompose_first {n : ℕ} (v : Bool) (X : QMatrix (1+n))
    (hsupport : ∀ y x, ¬ (y (left 1 n 0) = v ∧ x (left 1 n 0) = !v) → X y x = 0) :
    X = matrixTensor (unaryRaise v) (firstSlice v X) := by
  classical
  ext y x
  by_cases hy : (y ∘ left 1 n) = (fun _ => v)
  · by_cases hx : (x ∘ left 1 n) = (fun _ => !v)
    · have hyy : join (fun _ => v) (y ∘ right 1 n) = y := by rw [← hy,join_split]
      have hxx : join (fun _ => !v) (x ∘ right 1 n) = x := by rw [← hx,join_split]
      simp [matrixTensor,unaryRaise,firstSlice,hy,hx,hyy,hxx]
    · have hx0 : x (left 1 n 0) ≠ !v := by
        simpa only [oneBit_eq_const_iff,Function.comp_apply] using hx
      rw [hsupport y x (fun h => hx0 h.2)]
      simp only [matrixTensor,unaryRaise,Matrix.single_apply_of_col_ne _ _ (Ne.symm hx),zero_mul]
  · have hy0 : y (left 1 n 0) ≠ v := by
      simpa only [oneBit_eq_const_iff,Function.comp_apply] using hy
    rw [hsupport y x (fun h => hy0 h.1)]
    simp only [matrixTensor,unaryRaise,Matrix.single_apply_of_row_ne (Ne.symm hy),zero_mul]

/-- A second active rail makes the corresponding column of the residual block zero. -/
theorem firstSlice_column_zero {n : ℕ} (v w : Bool) (X : QMatrix (1+n)) (j : Fin n)
    (hsupport : ∀ y x, ¬ (y (right 1 n j) = w ∧ x (right 1 n j) = !w) → X y x = 0)
    (y : Bits n) (hy : y j = w) : ∀ z, firstSlice v X z y = 0 := by
  intro z
  apply hsupport
  intro h
  have hh : y j = !w := (congrFun (join_right (fun _ => !v) y) j).symm.trans h.2
  rw [hy] at hh
  cases w <;> simp at hh

/-- A nonzero oriented slice with a second active rail has a positive diagonal
self-commutator entry. The multiplier is real, as required by a real Lie algebra. -/
theorem firstSlice_self_commutator_pos {n : ℕ} (v w : Bool) (X : QMatrix (1+n))
    (j : Fin n)
    (hsupport : ∀ y x, ¬ (y (right 1 n j) = w ∧ x (right 1 n j) = !w) → X y x = 0)
    (y x : Bits n) (hy : y j = w) (hentry : firstSlice v X y x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      (firstSlice v X * (firstSlice v X).conjTranspose -
        (firstSlice v X).conjTranspose * firstSlice v X) y y = (r : ℂ) :=
  self_commutator_diagonal_pos _ y x hentry (firstSlice_column_zero v w X j hsupport y hy)

/-- Support formulation used by the physical joint-weight construction. -/
theorem decompose_first_of_supports {n : ℕ} {p : Fin (1+n) → Option Bool}
    {X : QMatrix (1+n)} (hX : PhysicalWireRelabeling.Supports p X)
    {v : Bool} (hv : p 0 = some v) :
    X = matrixTensor (unaryRaise v) (firstSlice v X) := by
  apply decompose_first
  intro y x h
  by_contra hn
  have hs := hX y x hn 0
  have hh : y 0 = v ∧ x 0 = !v := by simpa only [hv,JointWeightProjection.Matches] using hs
  exact h hh

/-- Replacing only the first bit leaves every other physical wire unchanged. -/
theorem join_replace_first {n : ℕ} (a : Bits 1) (y : Bits (1+n))
    (k : Fin (1+n)) (hk : k ≠ 0) : join a (y ∘ right 1 n) k = y k := by
  revert hk
  refine Fin.addCases (fun i hi => ?_) (fun i hi => ?_) k
  · have hz : left 1 n i = 0 := by apply Fin.ext; simp [left,Fin.eq_zero i]
    exact (hi hz).elim
  · exact congrFun (join_right a (y ∘ right 1 n)) i

/-- The nonzero entry in a supported matrix survives in its residual block. -/
theorem firstSlice_entry_of_supports {n : ℕ} {p : Fin (1+n) → Option Bool}
    {X : QMatrix (1+n)} (hX : PhysicalWireRelabeling.Supports p X)
    {v : Bool} (hv : p 0 = some v) (y x : Bits (1+n)) (hentry : X y x ≠ 0) :
    firstSlice v X (y ∘ right 1 n) (x ∘ right 1 n) = X y x := by
  have hs : y 0 = v ∧ x 0 = !v := by
    simpa only [hv,JointWeightProjection.Matches] using hX y x hentry 0
  have hy : (y ∘ left 1 n) = (fun _ => v) := (oneBit_eq_const_iff _ _).mpr hs.1
  have hx : (x ∘ left 1 n) = (fun _ => !v) := (oneBit_eq_const_iff _ _).mpr hs.2
  unfold firstSlice
  rw [← hy,← hx,join_split,join_split]

/-- Two active joint weights give a positive diagonal coefficient after the first
rail is removed. This is the positivity needed for real hopping normalization. -/
theorem firstSlice_pos_of_supports {n : ℕ} {p : Fin (1+n) → Option Bool}
    {X : QMatrix (1+n)} (hX : PhysicalWireRelabeling.Supports p X)
    {v w : Bool} (hv : p 0 = some v) {k : Fin (1+n)} (hk : k ≠ 0)
    (hw : p k = some w) (y x : Bits (1+n)) (hentry : X y x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      (firstSlice v X * (firstSlice v X).conjTranspose -
        (firstSlice v X).conjTranspose * firstSlice v X)
        (y ∘ right 1 n) (y ∘ right 1 n) = (r : ℂ) := by
  apply self_commutator_diagonal_pos _ _ (x ∘ right 1 n)
  · rwa [firstSlice_entry_of_supports hX hv y x hentry]
  · intro z
    by_contra hn
    have hsPair : y k = w ∧ x k = !w := by
      simpa only [hw,JointWeightProjection.Matches] using hX y x hentry k
    have hs := hsPair.1
    have hh := hX (join (fun _ => v) z) (join (fun _ => !v) (y ∘ right 1 n)) hn k
    have hh' : join (fun _ => !v) (y ∘ right 1 n) k = !w := by
      simp only [hw,JointWeightProjection.Matches] at hh
      exact hh.2
    rw [join_replace_first _ _ k hk,hs] at hh'
    cases w <;> simp at hh'

private theorem split_first_assoc {n : ℕ} (x : Bits (1+(n+1))) :
    (x ∘ left (1+n) 1) ∘ left 1 n = x ∘ left 1 (n+1) := by
  funext i
  simp only [Function.comp_apply]
  congr 1

private theorem split_middle_assoc {n : ℕ} (x : Bits (1+(n+1))) :
    (x ∘ left (1+n) 1) ∘ right 1 n = (x ∘ right 1 (n+1)) ∘ left n 1 := by
  funext i
  simp only [Function.comp_apply]
  congr 1

private theorem split_last_assoc {n : ℕ} (x : Bits (1+(n+1))) :
    x ∘ right (1+n) 1 = (x ∘ right 1 (n+1)) ∘ right n 1 := by
  funext i
  simp only [Function.comp_apply]
  congr 1
  apply Fin.ext
  simp [right]

/-- Ordered tensor associativity for first, shared, and last wire blocks. -/
theorem matrixTensor_assoc_outer {n : ℕ} (A : QMatrix 1) (D : QMatrix n) (B : QMatrix 1) :
    matrixTensor (matrixTensor A D) B = matrixTensor A (matrixTensor D B) := by
  ext y x
  simp only [matrixTensor]
  rw [split_first_assoc (n := n) y,split_first_assoc (n := n) x,
    split_middle_assoc (n := n) y,split_middle_assoc (n := n) x,
    split_last_assoc (n := n) y,split_last_assoc (n := n) x,mul_assoc]

/-- The permutation exchanges only the two outer wires. -/
def outerSwap (n : ℕ) : Equiv.Perm (Fin (1+(n+1))) :=
  Equiv.swap 0 (Fin.last (1+n))

private theorem first_index {n : ℕ} (i : Fin 1) :
    left 1 (n+1) i = (0 : Fin (1+(n+1))) := by
  apply Fin.ext
  simp [left,Fin.eq_zero i]

private theorem last_index {n : ℕ} (i : Fin 1) :
    right 1 (n+1) (right n 1 i) = Fin.last (1+n) := by
  apply Fin.ext
  simp [right,Fin.eq_zero i]

private theorem outerSwap_first {n : ℕ} (x : Bits (1+(n+1))) :
    (x ∘ outerSwap n) ∘ left 1 (n+1) =
      (x ∘ right 1 (n+1)) ∘ right n 1 := by
  funext i
  simp only [Function.comp_apply,first_index,last_index,outerSwap,Equiv.swap_apply_left]

private theorem outerSwap_last {n : ℕ} (x : Bits (1+(n+1))) :
    ((x ∘ outerSwap n) ∘ right 1 (n+1)) ∘ right n 1 =
      x ∘ left 1 (n+1) := by
  funext i
  simp only [Function.comp_apply,first_index,last_index,outerSwap,Equiv.swap_apply_right]

private theorem outerSwap_middle {n : ℕ} (x : Bits (1+(n+1))) :
    ((x ∘ outerSwap n) ∘ right 1 (n+1)) ∘ left n 1 =
      (x ∘ right 1 (n+1)) ∘ left n 1 := by
  funext i
  simp only [Function.comp_apply,outerSwap]
  rw [Equiv.swap_apply_of_ne_of_ne]
  · intro h
    have he := congrArg Fin.val h
    simp [right,left] at he
  · intro h
    have he := congrArg Fin.val h
    simp [right,left] at he
    omega

/-- Exchanging the outer coordinates sends the left active copy to the right
active copy, leaving the entire shared block untouched. -/
theorem permute_outerSwap_sharedLeft {n : ℕ} (v : Bool) (D : QMatrix n) :
    PhysicalWireRelabeling.permute (outerSwap n) (sharedLeft v D) = sharedRight v D := by
  ext y x
  simp only [PhysicalWireRelabeling.permute_apply,sharedLeft,sharedRight,matrixTensor,
    outerSwap_first,outerSwap_middle]
  rw [outerSwap_last (n := n) y,outerSwap_last (n := n) x]
  ring

end AmplitudeNorm.SharedRailBracket
