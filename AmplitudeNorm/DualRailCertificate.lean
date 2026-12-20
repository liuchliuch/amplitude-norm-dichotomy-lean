import AmplitudeNorm.PhysicalModel

/-!
# Exact dual-rail odd-cap coefficient certificate

This is an algebraic identity on every physical basis input, including noncode
inputs. It does not assert that an odd cap or the vectorized resource can be
prepared by the physical library. The resource scaling parameter is explicit;
no normalization or efficient state-preparation theorem is assumed or proved.
-/
namespace AmplitudeNorm.DualRail

open scoped BigOperators

abbrev Rail := Bool × Bool
abbrev Rails (r : ℕ) := Fin r → Rail

def encode (b : Bool) : Rail := (b, !b)
def reference (b : Bool) : Rail := (!b, b)
def encodeWord {r : ℕ} (a : Bits r) : Rails r := fun i => encode (a i)
def referenceWord {r : ℕ} (a : Bits r) : Rails r := fun i => reference (a i)

def oddCap (c d : ℂ) (x : Rail) : ℂ :=
  match x with
  | (false, true) => c
  | (true, false) => d
  | _ => 0

/-- Pairwise contraction with the bitwise-complemented resource reference. -/
def pairCap (c d : ℂ) (z x : Rail) : ℂ :=
  oddCap c d (z.1, x.1) * oddCap c d (z.2, x.2)

theorem pairCap_reference (c d : ℂ) (a : Bool) (x : Rail) :
    pairCap c d (reference a) x = if x = encode a then c * d else 0 := by
  rcases x with ⟨u, v⟩
  cases a <;> cases u <;> cases v <;> simp [pairCap, reference, oddCap, encode, mul_comm]

@[simp] theorem pairCap_zero_zero (c d : ℂ) (a : Bool) :
    pairCap c d (reference a) (false, false) = 0 := by
  cases a <;> simp [pairCap, reference, oddCap]

@[simp] theorem pairCap_one_one (c d : ℂ) (a : Bool) :
    pairCap c d (reference a) (true, true) = 0 := by
  cases a <;> simp [pairCap, reference, oddCap]

def capWord {r : ℕ} (c d : ℂ) (z x : Rails r) : ℂ :=
  ∏ i, pairCap c d (z i) (x i)

theorem capWord_reference {r : ℕ} (c d : ℂ) (a : Bits r) (x : Rails r) :
    capWord c d (referenceWord a) x = if x = encodeWord a then (c * d) ^ r else 0 := by
  classical
  simp only [capWord, referenceWord, pairCap_reference]
  by_cases h : x = encodeWord a
  · subst x
    simp [encodeWord]
  · rw [ite_eq_right_iff.mpr (fun he => False.elim (h he))]
    have hn : ∃ i, x i ≠ encode (a i) := by
      by_contra hn
      apply h
      funext i
      push Not at hn
      exact hn i
    obtain ⟨i, hi⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Unnormalized vectorization, with encoded outputs and complemented reference rails. -/
noncomputable def rawResource {r s : ℕ} (M : Matrix (Bits s) (Bits r) ℂ)
    (y : Rails s) (z : Rails r) : ℂ :=
  ∑ b, ∑ a, if y = encodeWord b ∧ z = referenceWord a then M b a else 0

/-- The scaled resource; choosing `f` to be the resource norm is a separate obligation. -/
noncomputable def resource {r s : ℕ} (M : Matrix (Bits s) (Bits r) ℂ)
    (f : ℂ) (y : Rails s) (z : Rails r) : ℂ := rawResource M y z / f

/-- Actual contraction over every physical reference-rail string. -/
noncomputable def extraction {r s : ℕ} (M : Matrix (Bits s) (Bits r) ℂ)
    (c d f : ℂ) : Matrix (Rails s) (Rails r) ℂ :=
  fun y x => ∑ z, resource M f y z * capWord c d z x

/-- The logical matrix padded by zero outside the dual-rail code on both sides. -/
noncomputable def encodedOperator {r s : ℕ} (M : Matrix (Bits s) (Bits r) ℂ) :
    Matrix (Rails s) (Rails r) ℂ :=
  fun y x => ∑ b, ∑ a, if y = encodeWord b ∧ x = encodeWord a then M b a else 0

/-- Coefficient identity on ALL physical inputs and outputs, not just codewords.
The identity even holds for zero `f` with Lean's totalized division; applications
using a normalized resource should require `f ≠ 0`. -/
theorem extraction_coefficient {r s : ℕ} (M : Matrix (Bits s) (Bits r) ℂ)
    (c d f : ℂ) (y : Rails s) (x : Rails r) :
    extraction M c d f y x = ((c * d) ^ r / f) * encodedOperator M y x := by
  classical
  simp only [extraction, resource, rawResource, encodedOperator, Finset.sum_div,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hy : y = encodeWord b
  · simp only [hy, true_and]
    simp only [ite_div, zero_div, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [capWord_reference]
    by_cases hx : x = encodeWord a
    · simp [hx]; ring
    · simp [hx]
  · simp [hy]

theorem extraction_matrix {r s : ℕ} (M : Matrix (Bits s) (Bits r) ℂ)
    (c d f : ℂ) : extraction M c d f = ((c * d) ^ r / f) • encodedOperator M := by
  ext y x
  exact extraction_coefficient M c d f y x

theorem encodeWord_injective {r : ℕ} : Function.Injective (@encodeWord r) := by
  intro a b h
  funext i
  exact congrArg Prod.fst (congrFun h i)

@[simp] theorem encodedOperator_on_code {r s : ℕ}
    (M : Matrix (Bits s) (Bits r) ℂ) (b : Bits s) (a : Bits r) :
    encodedOperator M (encodeWord b) (encodeWord a) = M b a := by
  classical
  simp [encodedOperator, encodeWord_injective.eq_iff, ite_and]

/-- Every noncode physical input column vanishes identically. -/
theorem extraction_noncode_input {r s : ℕ} (M : Matrix (Bits s) (Bits r) ℂ)
    (c d f : ℂ) (y : Rails s) (x : Rails r) (hx : x ∉ Set.range encodeWord) :
    extraction M c d f y x = 0 := by
  classical
  rw [extraction_coefficient]
  have hne : ∀ a : Bits r, x ≠ encodeWord a := by
    intro a ha
    exact hx ⟨a, ha.symm⟩
  simp [encodedOperator, hne]

/-- Computational-basis encoding matrix `J`. -/
noncomputable def codeEmbedding (r : ℕ) : Matrix (Rails r) (Bits r) ℂ :=
  fun x a => if x = encodeWord a then 1 else 0

/-- The coefficient definition is precisely `J_out M J_in†`. -/
theorem encodedOperator_eq {r s : ℕ} (M : Matrix (Bits s) (Bits r) ℂ) :
    encodedOperator M = codeEmbedding s * M * (codeEmbedding r).conjTranspose := by
  classical
  ext y x
  simp only [encodedOperator, Matrix.mul_apply, Matrix.conjTranspose_apply,
    codeEmbedding, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases hy : y = encodeWord a <;> by_cases hx : x = encodeWord b <;> simp [hy, hx]

end AmplitudeNorm.DualRail
