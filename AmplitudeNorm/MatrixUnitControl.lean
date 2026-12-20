import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Matrix.Basis
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Algebraic control from matrix units. This file proves a Lie-algebra statement,
not a statement about closed Lie groups or physically available controls. -/
namespace AmplitudeNorm.MatrixUnitControl

open scoped BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Commutators propagate directed matrix units through an intermediate vertex. -/
theorem bracket_single_chain (i j k : n) (hik : i ≠ k) :
    ⁅Matrix.single i j (1 : R), Matrix.single j k (1 : R)⁆ = Matrix.single i k 1 := by
  change Matrix.single i j (1 : R) * Matrix.single j k 1 -
    Matrix.single j k 1 * Matrix.single i j 1 = _
  simp [Matrix.single_mul_single_of_ne, hik.symm]

/-- Opposite directed controls generate a diagonal difference. -/
theorem bracket_single_reverse (i j : n) :
    ⁅Matrix.single i j (1 : R), Matrix.single j i (1 : R)⁆ =
      Matrix.single i i 1 - Matrix.single j j 1 := by
  change Matrix.single i j (1 : R) * Matrix.single j i 1 -
    Matrix.single j i 1 * Matrix.single i j 1 = _
  simp

/-- Edge controls propagate along every graph walk with distinct endpoints. -/
theorem single_mem_of_walk (L : LieSubalgebra R (Matrix n n R))
    (G : SimpleGraph n)
    (hedge : ∀ i j, G.Adj i j → Matrix.single i j (1 : R) ∈ L)
    {i j : n} (p : G.Walk i j) (hij : i ≠ j) :
    Matrix.single i j (1 : R) ∈ L := by
  induction p with
  | nil => exact (hij rfl).elim
  | @cons i k j hik p ih =>
    by_cases hkj : k = j
    · subst k
      exact hedge i j hik
    · rw [← bracket_single_chain i k j hij]
      exact L.lie_mem (hedge i k hik) (ih hkj)

/-- Connectivity, with both edge orientations available, yields every off-diagonal unit. -/
theorem single_mem_of_preconnected (L : LieSubalgebra R (Matrix n n R))
    (G : SimpleGraph n) (hG : G.Preconnected)
    (hedge : ∀ i j, G.Adj i j → Matrix.single i j (1 : R) ∈ L)
    (i j : n) (hij : i ≠ j) : Matrix.single i j (1 : R) ∈ L := by
  obtain ⟨p⟩ := hG i j
  exact single_mem_of_walk L G hedge p hij

/-- Scalar multiples of available off-diagonal units remain available. -/
theorem single_mem (L : LieSubalgebra R (Matrix n n R))
    (hunit : ∀ i j, i ≠ j → Matrix.single i j (1 : R) ∈ L)
    (i j : n) (hij : i ≠ j) (r : R) : Matrix.single i j r ∈ L := by
  simpa [Matrix.smul_single] using L.smul_mem r (hunit i j hij)

/-- Every diagonal difference follows from the off-diagonal units. -/
theorem diagonal_difference_mem (L : LieSubalgebra R (Matrix n n R))
    (hunit : ∀ i j, i ≠ j → Matrix.single i j (1 : R) ∈ L)
    (i j : n) (r : R) : Matrix.single i i r - Matrix.single j j r ∈ L := by
  by_cases hij : i = j
  · subst j
    simp
  · have h := L.lie_mem (hunit i j hij) (hunit j i (Ne.symm hij))
    rw [bracket_single_reverse] at h
    simpa [smul_sub, Matrix.smul_single] using L.smul_mem r h

/-- Off-diagonal units span the matrices with zero diagonal. -/
theorem zero_diagonal_mem (L : LieSubalgebra R (Matrix n n R))
    (hunit : ∀ i j, i ≠ j → Matrix.single i j (1 : R) ∈ L)
    (M : Matrix n n R) (hdiag : ∀ i, M i i = 0) : M ∈ L := by
  rw [Matrix.matrix_eq_sum_single M]
  apply L.sum_mem
  intro i hi
  apply L.sum_mem
  intro j hj
  by_cases hij : i = j
  · subst j
    simp [hdiag]
  · exact single_mem L hunit i j hij (M i j)

/-- A trace-zero diagonal is a sum of diagonal differences relative to one index. -/
theorem diagonal_trace_zero_mem (L : LieSubalgebra R (Matrix n n R))
    (hunit : ∀ i j, i ≠ j → Matrix.single i j (1 : R) ∈ L)
    (a : n) (d : n → R) (hd : ∑ i, d i = 0) : Matrix.diagonal d ∈ L := by
  have hs : (∑ i, (Matrix.single i i (d i) - Matrix.single a a (d i))) ∈ L := by
    apply L.sum_mem
    intro i hi
    exact diagonal_difference_mem L hunit i a (d i)
  have heq : (∑ i, Matrix.single a a (d i)) = 0 := by
    calc
      _ = Matrix.single a a (∑ i, d i) := by
        exact (map_sum (Matrix.singleLinearMap R a a) d Finset.univ).symm
      _ = 0 := by simp [hd]
  simpa [Finset.sum_sub_distrib, Matrix.sum_single_eq_diagonal, heq] using hs

/-- Complete off-diagonal control contains the special linear Lie algebra.
No division or characteristic assumption is needed. -/
theorem sl_le_of_single_mem (L : LieSubalgebra R (Matrix n n R))
    (hunit : ∀ i j, i ≠ j → Matrix.single i j (1 : R) ∈ L) :
    LieAlgebra.SpecialLinear.sl n R ≤ L := by
  intro M hM
  have htrace : Matrix.trace M = 0 := hM
  cases isEmpty_or_nonempty n with
  | inl he =>
    have hzero : M = 0 := by ext i; exact isEmptyElim i
    simp [hzero]
  | inr hn =>
    obtain ⟨a⟩ := hn
    have hd : Matrix.diagonal (Matrix.diag M) ∈ L :=
      diagonal_trace_zero_mem L hunit a (Matrix.diag M) htrace
    have ho : M - Matrix.diagonal (Matrix.diag M) ∈ L := by
      apply zero_diagonal_mem L hunit
      intro i
      simp
    simpa using L.add_mem ho hd

/-- Connected undirected edges, available in both directions, generate `sl`. -/
theorem sl_le_of_preconnected (L : LieSubalgebra R (Matrix n n R))
    (G : SimpleGraph n) (hG : G.Preconnected)
    (hedge : ∀ i j, G.Adj i j → Matrix.single i j (1 : R) ∈ L) :
    LieAlgebra.SpecialLinear.sl n R ≤ L :=
  sl_le_of_single_mem L (single_mem_of_preconnected L G hG hedge)

/-- If the controlled algebra is trace-zero, connected edge control gives equality. -/
theorem eq_sl_of_preconnected (L : LieSubalgebra R (Matrix n n R))
    (G : SimpleGraph n) (hG : G.Preconnected)
    (hedge : ∀ i j, G.Adj i j → Matrix.single i j (1 : R) ∈ L)
    (hL : L ≤ LieAlgebra.SpecialLinear.sl n R) :
    L = LieAlgebra.SpecialLinear.sl n R :=
  le_antisymm hL (sl_le_of_preconnected L G hG hedge)

/-- Connected-graph version of the containment theorem. -/
theorem sl_le_of_connected (L : LieSubalgebra R (Matrix n n R))
    (G : SimpleGraph n) (hG : G.Connected)
    (hedge : ∀ i j, G.Adj i j → Matrix.single i j (1 : R) ∈ L) :
    LieAlgebra.SpecialLinear.sl n R ≤ L :=
  sl_le_of_preconnected L G hG.preconnected hedge

/-- Connected-graph version of the algebraic controllability criterion. -/
theorem eq_sl_of_connected (L : LieSubalgebra R (Matrix n n R))
    (G : SimpleGraph n) (hG : G.Connected)
    (hedge : ∀ i j, G.Adj i j → Matrix.single i j (1 : R) ∈ L)
    (hL : L ≤ LieAlgebra.SpecialLinear.sl n R) :
    L = LieAlgebra.SpecialLinear.sl n R :=
  eq_sl_of_preconnected L G hG.preconnected hedge hL

end AmplitudeNorm.MatrixUnitControl
