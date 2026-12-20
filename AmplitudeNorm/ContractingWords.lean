import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive words from a contracting atlas

This proves the backward-choice and forward-error portion of the contracting
state compiler (paper Lemma `contracting-state-compiler`). The atlas is an
explicit hypothesis. Density-to-atlas, matrix realization, algebraic exact
arithmetic, and running-time estimates are not asserted here.
-/
namespace AmplitudeNorm.ContractingWords

variable {ι X : Type*} [SeminormedAddCommGroup X]

/-- The head acts last: this is the positive word with its rightmost letter
applied first. No inverse letter occurs in this evaluation. -/
def word (g : ι → X → X) : List ι → X → X
  | [], x => x
  | i :: w, x => g i (word g w x)

omit [SeminormedAddCommGroup X] in
/-- Only the larger domain is required to be forward invariant. -/
theorem word_mem {g : ι → X → X} {B' : Set X}
    (hinv : ∀ i, ∀ x ∈ B', g i x ∈ B')
    (w : List ι) {x : X} (hx : x ∈ B') : word g w x ∈ B' := by
  induction w with
  | nil => exact hx
  | cons i w ih => exact hinv i _ ih

theorem word_contracts {g : ι → X → X} {B' : Set X}
    (hinv : ∀ i, ∀ x ∈ B', g i x ∈ B')
    (hcontract : ∀ i, ∀ x ∈ B', ∀ y ∈ B',
      ‖g i x - g i y‖ ≤ (1 / 3 : ℝ) * ‖x - y‖)
    (w : List ι) {x y : X} (hx : x ∈ B') (hy : y ∈ B') :
    ‖word g w x - word g w y‖ ≤ (1 / 3 : ℝ) ^ w.length * ‖x - y‖ := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    calc
      ‖word g (i :: w) x - word g (i :: w) y‖
          ≤ (1 / 3 : ℝ) * ‖word g w x - word g w y‖ :=
        hcontract i _ (word_mem hinv w hx) _ (word_mem hinv w hy)
      _ ≤ (1 / 3 : ℝ) * ((1 / 3 : ℝ) ^ w.length * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 3 : ℝ) ^ (i :: w).length * ‖x - y‖ := by
        simp [pow_succ]; ring

omit [SeminormedAddCommGroup X] in
/-- A covering by inverse branches gives an actual index list and a backward
endpoint in the small domain. No forward invariance of that domain is used. -/
theorem backward_word {g : ι → X → X} {B : Set X}
    (hcover : ∀ z ∈ B, ∃ i y, y ∈ B ∧ g i y = z)
    (k : ℕ) {z : X} (hz : z ∈ B) :
    ∃ w : List ι, ∃ y : X, w.length = k ∧ y ∈ B ∧ word g w y = z := by
  induction k generalizing z with
  | zero => exact ⟨[], z, rfl, hz, rfl⟩
  | succ k ih =>
    obtain ⟨i, v, hv, hiv⟩ := hcover z hz
    obtain ⟨w, y, hw, hy, hwy⟩ := ih hv
    exact ⟨i :: w, y, by simp [hw], hy, by simp [word, hwy, hiv]⟩

/-- Analytic positive-word approximation from a supplied atlas. For a finite
alphabet take `ι = Fin t`. The hypotheses deliberately do not include
`g i B ⊆ B`: backward choices stay in `B`, forward orbits stay in `B'`.
All suffixes describe the forward intermediate states (rightmost first). -/
theorem positive_word_approximation {g : ι → X → X} {B B' : Set X} {R : ℝ}
    (hsub : B ⊆ B') (hzero : (0 : X) ∈ B')
    (hbound : ∀ y ∈ B, ‖y‖ ≤ R)
    (hinv : ∀ i, ∀ x ∈ B', g i x ∈ B')
    (hcontract : ∀ i, ∀ x ∈ B', ∀ y ∈ B',
      ‖g i x - g i y‖ ≤ (1 / 3 : ℝ) * ‖x - y‖)
    (hcover : ∀ z ∈ B, ∃ i y, y ∈ B ∧ g i y = z)
    (k : ℕ) {z : X} (hz : z ∈ B) :
    ∃ w : List ι, ∃ y : X,
      w.length = k ∧ y ∈ B ∧ word g w y = z ∧
      (∀ v : List ι, v.IsSuffix w → word g v 0 ∈ B') ∧
      ‖word g w 0 - z‖ ≤ R * (1 / 3 : ℝ) ^ k := by
  obtain ⟨w, y, hw, hy, hwy⟩ := backward_word hcover k hz
  refine ⟨w, y, hw, hy, hwy, ?_, ?_⟩
  · intro v _
    exact word_mem hinv v hzero
  · calc
      ‖word g w 0 - z‖ = ‖word g w 0 - word g w y‖ := by rw [hwy]
      _ ≤ (1 / 3 : ℝ) ^ w.length * ‖(0 : X) - y‖ :=
        word_contracts hinv hcontract w hzero (hsub hy)
      _ = (1 / 3 : ℝ) ^ k * ‖y‖ := by simp [hw]
      _ ≤ (1 / 3 : ℝ) ^ k * R :=
        mul_le_mul_of_nonneg_left (hbound y hy) (by positivity)
      _ = R * (1 / 3 : ℝ) ^ k := mul_comm _ _

variable {K : Type*} [NormedField K]

/-- Product of first-coordinate multipliers along the forward projective
orbit. The innermost factor is evaluated first, as in `word`. -/
def scalarProduct (g : ι → X → X) (a : ι → X → K) : List ι → X → K
  | [], _ => 1
  | i :: w, x => a i (word g w x) * scalarProduct g a w x

omit [SeminormedAddCommGroup X] in
/-- Uniform upper and positive lower bounds on each coordinate multiplier
give exponential bounds for the actual orbit-dependent product. -/
theorem scalarProduct_bounds {g : ι → X → X} {a : ι → X → K}
    {B' : Set X} {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hinv : ∀ i, ∀ x ∈ B', g i x ∈ B')
    (ha : ∀ i, ∀ x ∈ B', lo ≤ ‖a i x‖ ∧ ‖a i x‖ ≤ hi)
    (w : List ι) {x : X} (hx : x ∈ B') :
    lo ^ w.length ≤ ‖scalarProduct g a w x‖ ∧
      ‖scalarProduct g a w x‖ ≤ hi ^ w.length := by
  induction w with
  | nil => simp [scalarProduct]
  | cons i w ih =>
    obtain ⟨hal, hau⟩ := ha i _ (word_mem hinv w hx)
    constructor
    · calc
        lo ^ (i :: w).length = lo * lo ^ w.length := by
          simp [pow_succ]; ring
        _ ≤ ‖a i (word g w x)‖ * ‖scalarProduct g a w x‖ :=
          mul_le_mul hal ih.1 (by positivity) (norm_nonneg _)
        _ = ‖scalarProduct g a (i :: w) x‖ := by simp [scalarProduct, norm_mul]
    · calc
        ‖scalarProduct g a (i :: w) x‖ =
            ‖a i (word g w x)‖ * ‖scalarProduct g a w x‖ := by
          simp [scalarProduct, norm_mul]
        _ ≤ hi * hi ^ w.length :=
          mul_le_mul hau ih.2 (norm_nonneg _) hhi
        _ = hi ^ (i :: w).length := by simp [pow_succ]; ring

omit [SeminormedAddCommGroup X] in
/-- In particular, no first-coordinate product vanishes. -/
theorem scalarProduct_ne_zero {g : ι → X → X} {a : ι → X → K}
    {B' : Set X} {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hinv : ∀ i, ∀ x ∈ B', g i x ∈ B')
    (ha : ∀ i, ∀ x ∈ B', lo ≤ ‖a i x‖ ∧ ‖a i x‖ ≤ hi)
    (w : List ι) {x : X} (hx : x ∈ B') : scalarProduct g a w x ≠ 0 := by
  have hb := (scalarProduct_bounds hlo hhi hinv ha w hx).1
  have hp : 0 < ‖scalarProduct g a w x‖ := lt_of_lt_of_le (pow_pos hlo _) hb
  exact norm_pos_iff.mp hp

end AmplitudeNorm.ContractingWords
