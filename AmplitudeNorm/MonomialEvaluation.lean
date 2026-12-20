import AmplitudeNorm.PhysicalModel

/-!
# Exact single-path evaluation of weighted permutations

This is finite-dimensional algebra, not a running-time claim. In particular,
coefficient representation, placement compilation, and bit-cost bounds remain
separate obligations for a polynomial-time simulation theorem.
-/
namespace AmplitudeNorm.MonomialEvaluation

variable (ι K : Type*) [Field K]

/-- The input column `x` has its unique nonzero entry in row `perm x`. -/
structure WeightedPermutation where
  perm : Equiv.Perm ι
  weight : ι → K
  weight_ne_zero : ∀ x, weight x ≠ 0

variable {ι K} [Fintype ι] [DecidableEq ι]

namespace WeightedPermutation

def matrix (A : WeightedPermutation ι K) : Matrix ι ι K :=
  fun y x => if y = A.perm x then A.weight x else 0

/-- Execute `A`, then `B`; weights multiply along the unique path. -/
def followedBy (A B : WeightedPermutation ι K) : WeightedPermutation ι K where
  perm := A.perm.trans B.perm
  weight := fun x => B.weight (A.perm x) * A.weight x
  weight_ne_zero := fun x => mul_ne_zero (B.weight_ne_zero (A.perm x)) (A.weight_ne_zero x)

def identity : WeightedPermutation ι K where
  perm := Equiv.refl ι
  weight := fun _ => 1
  weight_ne_zero := fun _ => one_ne_zero

omit [Fintype ι] in
@[simp] theorem identity_matrix : (identity : WeightedPermutation ι K).matrix = 1 := by
  ext y x
  simp only [matrix, identity, Equiv.refl_apply, Matrix.one_apply]
  split_ifs <;> simp_all

/-- The matrix multiplication sum has exactly one possibly nonzero summand. -/
theorem matrix_then (A B : WeightedPermutation ι K) :
    (A.followedBy B).matrix = B.matrix * A.matrix := by
  ext y x
  simp only [Matrix.mul_apply, matrix]
  rw [Finset.sum_eq_single (A.perm x)]
  · simp only [followedBy, Equiv.trans_apply, ite_mul, zero_mul]
    split_ifs <;> simp_all
  · intro j hj hne
    simp [hne]
  · simp

def chain : List (WeightedPermutation ι K) → WeightedPermutation ι K
  | [] => identity
  | A :: rest => A.followedBy (chain rest)

/-- Matrix evaluation uses the same execution convention as `Circuit.eval`. -/
def evaluate : List (WeightedPermutation ι K) → Matrix ι ι K
  | [] => 1
  | A :: rest => evaluate rest * A.matrix

theorem chain_matrix (word : List (WeightedPermutation ι K)) :
    (chain word).matrix = evaluate word := by
  induction word with
  | nil => exact identity_matrix
  | cons A rest ih => simp only [chain, evaluate, matrix_then, ih]

/-- An independent recursive single-path evaluator: final basis label and
coefficient accumulated in execution order. -/
def run : List (WeightedPermutation ι K) → ι → ι × K
  | [], x => (x, 1)
  | A :: rest, x =>
      let r := run rest (A.perm x)
      (r.1, r.2 * A.weight x)

omit [Fintype ι] [DecidableEq ι] in
theorem run_eq_chain (word : List (WeightedPermutation ι K)) (x : ι) :
    run word x = ((chain word).perm x, (chain word).weight x) := by
  induction word generalizing x with
  | nil => rfl
  | cons A rest ih => simp [run, ih, chain, followedBy, Equiv.trans_apply]

/-- Exact amplitude evaluation: either the final path endpoint is `y`, giving
the product along the path, or the amplitude is zero. -/
theorem single_path_evaluation (word : List (WeightedPermutation ι K)) (x y : ι) :
    evaluate word y x = if y = (run word x).1 then (run word x).2 else 0 := by
  rw [run_eq_chain, ← chain_matrix]
  rfl

omit [Fintype ι] in
theorem matrix_ne_zero_iff (A : WeightedPermutation ι K) (x y : ι) :
    A.matrix y x ≠ 0 ↔ y = A.perm x := by
  simp [matrix, A.weight_ne_zero]

/-- Weighted permutations satisfy the physical model's literal monomiality. -/
theorem isMonomial {n : ℕ} (A : WeightedPermutation (Bits n) ℂ) :
    IsMonomial A.matrix := by
  constructor
  · intro x
    refine ⟨A.perm x, (A.matrix_ne_zero_iff _ _).mpr rfl, ?_⟩
    intro y hy
    exact (A.matrix_ne_zero_iff _ _).mp hy
  · intro y
    refine ⟨A.perm.symm y, ?_, ?_⟩
    · exact (A.matrix_ne_zero_iff _ _).mpr (A.perm.apply_symm_apply y).symm
    · intro x hx
      apply A.perm.injective
      rw [A.perm.apply_symm_apply]
      exact ((A.matrix_ne_zero_iff _ _).mp hx).symm

end WeightedPermutation
/-- Every literally monomial physical matrix has a weighted-permutation
representation. This existence proof makes no efficiency assertion. -/
theorem exists_weightedPermutation {n : ℕ} (U : QMatrix n) (hU : IsMonomial U) :
    ∃ A : WeightedPermutation (Bits n) ℂ, A.matrix = U := by
  classical
  choose f hf using fun x => (hU.1 x).exists
  have unique : ∀ x y, U y x ≠ 0 → y = f x := by
    intro x y hy
    exact (hU.1 x).unique hy (hf x)
  have inj : Function.Injective f := by
    intro x z hxz
    exact (hU.2 (f x)).unique (hf x) (by simpa [hxz] using hf z)
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x, hx, _⟩ := hU.2 y
    exact ⟨x, (unique x y hx).symm⟩
  let p : Equiv.Perm (Bits n) := Equiv.ofBijective f ⟨inj, surj⟩
  let A : WeightedPermutation (Bits n) ℂ :=
    { perm := p, weight := fun x => U (f x) x, weight_ne_zero := hf }
  refine ⟨A, ?_⟩
  ext y x
  change (if y = f x then U (f x) x else 0) = U y x
  split_ifs with heq
  · rw [heq]
  · exact (not_not.mp (fun h => heq (unique x y h))).symm

/-- Characterization bridges the generic algebra to the physical predicate. -/
theorem isMonomial_iff_weightedPermutation {n : ℕ} (U : QMatrix n) :
    IsMonomial U ↔ ∃ A : WeightedPermutation (Bits n) ℂ, A.matrix = U := by
  constructor
  · exact exists_weightedPermutation U
  · rintro ⟨A, rfl⟩
    exact A.isMonomial

/-- Literal monomiality is closed under matrix multiplication. -/
theorem isMonomial_mul {n : ℕ} (A B : QMatrix n)
    (hA : IsMonomial A) (hB : IsMonomial B) : IsMonomial (B * A) := by
  obtain ⟨a, rfl⟩ := exists_weightedPermutation A hA
  obtain ⟨b, rfl⟩ := exists_weightedPermutation B hB
  rw [← WeightedPermutation.matrix_then]
  exact WeightedPermutation.isMonomial _

/-- The exact zero/nonzero decision reduces to the single path's endpoint. -/
theorem single_path_nonzero_iff {n : ℕ}
    (word : List (WeightedPermutation (Bits n) ℂ)) (x y : Bits n) :
    WeightedPermutation.evaluate word y x ≠ 0 ↔
      y = (WeightedPermutation.run word x).1 := by
  rw [WeightedPermutation.run_eq_chain, ← WeightedPermutation.chain_matrix]
  exact WeightedPermutation.matrix_ne_zero_iff _ _ _

/-- Restricting a filled physical basis vector to its ordered ports recovers
exactly the supplied local basis vector. -/
theorem fillPorts_comp {m n : ℕ} (ports : Fin m ↪ Fin n)
    (fixedBits : Bits n) (input : Bits m) :
    fillPorts ports fixedBits input ∘ ports = input := by
  funext j
  exact fillPorts_on_port ports fixedBits input j

/-- Full vectors are determined by their ordered ports and untouched wires. -/
theorem bits_eq_of_ports_and_off {m n : ℕ} (ports : Fin m ↪ Fin n)
    (x y : Bits n) (hon : x ∘ ports = y ∘ ports)
    (hoff : ∀ i, i ∉ Set.range ports → x i = y i) : x = y := by
  funext i
  by_cases hi : i ∈ Set.range ports
  · obtain ⟨j, rfl⟩ := hi
    exact congrFun hon j
  · exact hoff i hi

/-- The physical placement formula exposes both its unchanged-wire condition
and its local nonzero entry. -/
theorem placed_matrix_ne_zero_iff {G : Library} {n : ℕ}
    (p : PlacedGate G n) (x y : Bits n) :
    p.matrix y x ≠ 0 ↔
      (∀ i, i ∉ Set.range p.wires → y i = x i) ∧
      G.matrix p.gate (y ∘ p.wires) (x ∘ p.wires) ≠ 0 := by
  classical
  simp only [PlacedGate.matrix]
  split_ifs <;> simp_all

/-- Monomiality survives arbitrary ordered injective placement on physical
wires, with all other wires unchanged. -/
theorem placed_isMonomial {G : Library} {n : ℕ} (p : PlacedGate G n)
    (h : IsMonomial (G.matrix p.gate)) : IsMonomial p.matrix := by
  classical
  constructor
  · intro x
    obtain ⟨localY, hnz, hu⟩ := h.1 (x ∘ p.wires)
    let y := fillPorts p.wires x localY
    have hyon : y ∘ p.wires = localY := fillPorts_comp _ _ _
    have hyoff : ∀ i, i ∉ Set.range p.wires → y i = x i :=
      fun i hi => fillPorts_off_port _ _ _ i hi
    refine ⟨y, (placed_matrix_ne_zero_iff p x y).mpr ⟨hyoff, ?_⟩, ?_⟩
    · simpa only [hyon] using hnz
    · intro z hz
      obtain ⟨hzoff, hznz⟩ := (placed_matrix_ne_zero_iff p x z).mp hz
      apply bits_eq_of_ports_and_off p.wires z y
      · rw [hyon]
        exact hu _ hznz
      · intro i hi
        exact (hzoff i hi).trans (hyoff i hi).symm
  · intro y
    obtain ⟨localX, hnz, hu⟩ := h.2 (y ∘ p.wires)
    let x := fillPorts p.wires y localX
    have hxon : x ∘ p.wires = localX := fillPorts_comp _ _ _
    have hxoff : ∀ i, i ∉ Set.range p.wires → x i = y i :=
      fun i hi => fillPorts_off_port _ _ _ i hi
    refine ⟨x, (placed_matrix_ne_zero_iff p x y).mpr ⟨?_, ?_⟩, ?_⟩
    · exact fun i hi => (hxoff i hi).symm
    · simpa only [hxon] using hnz
    · intro z hz
      obtain ⟨hzoff, hznz⟩ := (placed_matrix_ne_zero_iff p z y).mp hz
      apply bits_eq_of_ports_and_off p.wires z x
      · rw [hxon]
        exact hu _ hznz
      · intro i hi
        exact (hzoff i hi).symm.trans (hxoff i hi).symm

/-- A physical circuit over a monomial library remains literally monomial. -/
theorem circuit_isMonomial {G : Library} {n : ℕ}
    (hG : ∀ g, IsMonomial (G.matrix g)) (C : Circuit G n) :
    IsMonomial C.eval := by
  induction C with
  | nil =>
    rw [Circuit.eval_nil, ← WeightedPermutation.identity_matrix]
    exact WeightedPermutation.isMonomial _
  | cons p ps ih =>
    exact isMonomial_mul p.matrix (Circuit.eval ps) (placed_isMonomial p (hG p.gate)) ih

/-- An actual physical circuit has an exact single-path amplitude description.
This theorem asserts algebraic existence, not the complexity of finding it. -/
theorem circuit_single_path {G : Library} {n : ℕ}
    (hG : ∀ g, IsMonomial (G.matrix g)) (C : Circuit G n) :
    ∃ A : WeightedPermutation (Bits n) ℂ,
      ∀ x y, C.amplitude x y = if y = A.perm x then A.weight x else 0 := by
  obtain ⟨A, hA⟩ := exists_weightedPermutation C.eval (circuit_isMonomial hG C)
  refine ⟨A, ?_⟩
  intro x y
  rw [Circuit.amplitude, ← hA]
  rfl

/-- Physical circuit evaluation is the evaluation of one weighted permutation
per placed gate, preserving gate execution order and the list length. -/
theorem circuit_weighted_word {G : Library} {n : ℕ}
    (hG : ∀ g, IsMonomial (G.matrix g)) (C : Circuit G n) :
    ∃ word : List (WeightedPermutation (Bits n) ℂ),
      word.length = C.length ∧ WeightedPermutation.evaluate word = C.eval := by
  induction C with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons p ps ih =>
    obtain ⟨A, hA⟩ := exists_weightedPermutation p.matrix
      (placed_isMonomial p (hG p.gate))
    obtain ⟨word, hlen, heval⟩ := ih
    refine ⟨A :: word, ?_, ?_⟩
    · simp only [List.length_cons, hlen]
    · simp only [WeightedPermutation.evaluate, heval, hA, Circuit.eval_cons]

/-- Actual physical circuits over monomial libraries admit the recursive
single-path evaluator, with exactly one weighted step per placed gate. -/
theorem circuit_run_amplitude {G : Library} {n : ℕ}
    (hG : ∀ g, IsMonomial (G.matrix g)) (C : Circuit G n) :
    ∃ word : List (WeightedPermutation (Bits n) ℂ), word.length = C.length ∧
      ∀ x y, C.amplitude x y =
        if y = (WeightedPermutation.run word x).1 then
          (WeightedPermutation.run word x).2 else 0 := by
  obtain ⟨word, hlen, heval⟩ := circuit_weighted_word hG C
  refine ⟨word, hlen, ?_⟩
  intro x y
  rw [Circuit.amplitude, ← heval]
  exact WeightedPermutation.single_path_evaluation word x y

end AmplitudeNorm.MonomialEvaluation
