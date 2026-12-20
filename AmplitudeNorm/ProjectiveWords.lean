import AmplitudeNorm.ContractingWords
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# Actual matrix realization of projective positive words

The coordinate `none` is the initialized basis direction; `some i` are affine
chart coordinates. These are matrix identities, not an assumed realization.
The contracting atlas and its uniform denominator bounds remain hypotheses;
existence from density, algebraicity and complexity are not proved here.
-/
namespace AmplitudeNorm.ProjectiveWords

open ContractingWords

variable {ι α K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

/-- Affine chart vector `(1,z)`. -/
def chart (z : ι → K) : Option ι → K
  | none => 1
  | some i => z i

/-- Actual first coordinate of a matrix applied to the chart vector. -/
def denominator (A : Matrix (Option ι) (Option ι) K) (z : ι → K) : K :=
  (A.mulVec (chart z)) none

/-- The projective map defined by the actual matrix entries. -/
def action (A : Matrix (Option ι) (Option ι) K) (z : ι → K) : ι → K :=
  fun i => (A.mulVec (chart z)) (some i) / denominator A z

omit [DecidableEq ι] in
/-- Recovering the unnormalized vector from the projective coordinate and
its nonzero first coordinate. -/
theorem mulVec_chart (A : Matrix (Option ι) (Option ι) K) (z : ι → K)
    (h : denominator A z ≠ 0) :
    A.mulVec (chart z) = denominator A z • chart (action A z) := by
  funext i
  cases i with
  | none => simp [chart, denominator]
  | some i => simp [chart, action, mul_div_cancel₀, h]

/-- Matrix multiplication in the same rightmost-first convention as `word`. -/
def matrixWord (A : α → Matrix (Option ι) (Option ι) K) :
    List α → Matrix (Option ι) (Option ι) K
  | [] => 1
  | i :: w => A i * matrixWord A w

/-- The scalar product is exactly the accumulated first coordinate, with
its multipliers evaluated along the actual forward projective orbit. -/
theorem matrixWord_mulVec_chart
    (A : α → Matrix (Option ι) (Option ι) K) {B' : Set (ι → K)}
    (hinv : ∀ i, ∀ z ∈ B', action (A i) z ∈ B')
    (hden : ∀ i, ∀ z ∈ B', denominator (A i) z ≠ 0)
    (w : List α) {z : ι → K} (hz : z ∈ B') :
    (matrixWord A w).mulVec (chart z) =
      scalarProduct (fun i => action (A i)) (fun i => denominator (A i)) w z •
        chart (word (fun i => action (A i)) w z) := by
  induction w with
  | nil => simp [matrixWord, scalarProduct, word]
  | cons i w ih =>
    rw [matrixWord, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      mulVec_chart _ _ (hden i _ (word_mem hinv w hz))]
    simp only [scalarProduct, word, smul_smul]
    rw [mul_comm]

omit [Fintype ι] in
/-- The chart origin is precisely the first standard basis vector. -/
theorem chart_zero : chart (0 : ι → K) = Pi.single none 1 := by
  funext i
  cases i <;> simp [chart]

/-- Actual matrix output on the initialized first basis vector. -/
theorem matrixWord_basis
    (A : α → Matrix (Option ι) (Option ι) K) {B' : Set (ι → K)}
    (hzero : (0 : ι → K) ∈ B')
    (hinv : ∀ i, ∀ z ∈ B', action (A i) z ∈ B')
    (hden : ∀ i, ∀ z ∈ B', denominator (A i) z ≠ 0)
    (w : List α) :
    (matrixWord A w).mulVec (Pi.single none 1) =
      scalarProduct (fun i => action (A i)) (fun i => denominator (A i)) w 0 •
        chart (word (fun i => action (A i)) w 0) := by
  rw [← chart_zero]
  exact matrixWord_mulVec_chart A hinv hden w hzero

/-- Uniform denominator bounds give bounds on the actual first matrix
coordinate, not only on an abstract auxiliary product. -/
theorem matrixWord_first_bounds
    (A : α → Matrix (Option ι) (Option ι) K) {B' : Set (ι → K)}
    {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hzero : (0 : ι → K) ∈ B')
    (hinv : ∀ i, ∀ z ∈ B', action (A i) z ∈ B')
    (ha : ∀ i, ∀ z ∈ B', lo ≤ ‖denominator (A i) z‖ ∧
      ‖denominator (A i) z‖ ≤ hi) (w : List α) :
    let s := ((matrixWord A w).mulVec (Pi.single none 1)) none
    s ≠ 0 ∧ lo ^ w.length ≤ ‖s‖ ∧ ‖s‖ ≤ hi ^ w.length := by
  have hden : ∀ i, ∀ z ∈ B', denominator (A i) z ≠ 0 := by
    intro i z hz
    exact norm_pos_iff.mp (lt_of_lt_of_le hlo (ha i z hz).1)
  have heq := congrFun (matrixWord_basis A hzero hinv hden w) none
  simp only [Pi.smul_apply, chart, smul_eq_mul, mul_one] at heq
  dsimp only
  rw [heq]
  exact ⟨scalarProduct_ne_zero hlo hhi hinv ha w hzero,
    scalarProduct_bounds hlo hhi hinv ha w hzero⟩

/-- Dividing the actual output by its accumulated scalar recovers the
projective chart vector exactly. -/
theorem normalized_matrixWord
    (A : α → Matrix (Option ι) (Option ι) K) {B' : Set (ι → K)}
    {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hzero : (0 : ι → K) ∈ B')
    (hinv : ∀ i, ∀ z ∈ B', action (A i) z ∈ B')
    (ha : ∀ i, ∀ z ∈ B', lo ≤ ‖denominator (A i) z‖ ∧
      ‖denominator (A i) z‖ ≤ hi) (w : List α) :
    let s := scalarProduct (fun i => action (A i)) (fun i => denominator (A i)) w 0
    s⁻¹ • (matrixWord A w).mulVec (Pi.single none 1) =
      chart (word (fun i => action (A i)) w 0) := by
  have hden : ∀ i, ∀ z ∈ B', denominator (A i) z ≠ 0 := by
    intro i z hz
    exact norm_pos_iff.mp (lt_of_lt_of_le hlo (ha i z hz).1)
  dsimp only
  rw [matrixWord_basis A hzero hinv hden, smul_smul,
    inv_mul_cancel₀ (scalarProduct_ne_zero hlo hhi hinv ha w hzero), one_smul]

section Euclidean
variable {𝕜 : Type*} [RCLike 𝕜]

omit [DecidableEq ι] in
/-- Adding the fixed first chart coordinate preserves Euclidean distance.
This is the Euclidean norm, not the function-space supremum norm. -/
theorem chart_euclidean_distance (z u : ι → 𝕜) :
    ‖(WithLp.toLp 2 (chart z) : EuclideanSpace 𝕜 (Option ι)) -
      WithLp.toLp 2 (chart u)‖ =
    ‖(WithLp.toLp 2 z : EuclideanSpace 𝕜 ι) - WithLp.toLp 2 u‖ := by
  have hs : ‖(WithLp.toLp 2 (chart z) : EuclideanSpace 𝕜 (Option ι)) -
      WithLp.toLp 2 (chart u)‖ ^ 2 =
      ‖(WithLp.toLp 2 z : EuclideanSpace 𝕜 ι) - WithLp.toLp 2 u‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_option, chart]
  nlinarith [norm_nonneg ((WithLp.toLp 2 (chart z) : EuclideanSpace 𝕜 (Option ι)) -
    WithLp.toLp 2 (chart u)),
    norm_nonneg ((WithLp.toLp 2 z : EuclideanSpace 𝕜 ι) - WithLp.toLp 2 u)]

omit [DecidableEq ι] in
/-- The paper's target-coordinate rescaling multiplies chart error by the
modulus of that coordinate. -/
theorem scaled_chart_error (c : 𝕜) (z u : ι → 𝕜) :
    ‖c • (WithLp.toLp 2 (chart z) : EuclideanSpace 𝕜 (Option ι)) -
      c • WithLp.toLp 2 (chart u)‖ =
    ‖c‖ * ‖(WithLp.toLp 2 z : EuclideanSpace 𝕜 ι) - WithLp.toLp 2 u‖ := by
  rw [← smul_sub, norm_smul, chart_euclidean_distance]

/-- Euclidean error of the normalized actual matrix output, with the target
coordinate rescaling used in the state compiler. -/
theorem normalized_output_error
    (A : α → Matrix (Option ι) (Option ι) 𝕜) {B' : Set (ι → 𝕜)}
    {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hzero : (0 : ι → 𝕜) ∈ B')
    (hinv : ∀ i, ∀ z ∈ B', action (A i) z ∈ B')
    (ha : ∀ i, ∀ z ∈ B', lo ≤ ‖denominator (A i) z‖ ∧
      ‖denominator (A i) z‖ ≤ hi) (w : List α) (c : 𝕜) (target : ι → 𝕜) :
    let s := scalarProduct (fun i => action (A i)) (fun i => denominator (A i)) w 0
    ‖c • (WithLp.toLp 2 (s⁻¹ • (matrixWord A w).mulVec (Pi.single none 1)) :
        EuclideanSpace 𝕜 (Option ι)) - c • WithLp.toLp 2 (chart target)‖ =
      ‖c‖ * ‖(WithLp.toLp 2 (word (fun i => action (A i)) w 0) :
        EuclideanSpace 𝕜 ι) - WithLp.toLp 2 target‖ := by
  dsimp only
  rw [normalized_matrixWord A hlo hhi hzero hinv ha]
  exact scaled_chart_error c _ target

end Euclidean
end AmplitudeNorm.ProjectiveWords
