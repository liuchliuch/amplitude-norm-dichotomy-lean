import AmplitudeNorm.ResourceSimulationError
import AmplitudeNorm.LiveWireNetwork

/-! Explicit, deliberately coarse full-space bounds for routed resources.
The dimension loss is proved, not assumed. It costs only a linear number of
precision bits in the live-wire width and avoids a tensor-norm black box. -/
noncomputable section
namespace AmplitudeNorm.ResourceSimulationPlacement
open ResourceSimulationError CircuitTensor

variable {α β : Type*} [Fintype α] [Fintype β]

def matrixOperator (A : Matrix β α ℂ) : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β := by
  classical
  exact LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

/-- A finite Euclidean vector is bounded by the sum of its coordinate norms. -/
theorem norm_le_sum (v : EuclideanSpace ℂ α) : ‖v‖ ≤ ∑ i, ‖v i‖ := by
  classical
  have he : (∑ i, PiLp.single 2 i (v i) : EuclideanSpace ℂ α) = v := by
    ext j
    simp
  rw [← he]
  apply (norm_sum_le _ _).trans
  simp

/-- Entry bounds give a concrete dimension-dependent operator norm bound. -/
theorem matrixOperator_norm_le (A : Matrix β α ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ y x, ‖A y x‖ ≤ δ) :
    ‖matrixOperator A‖ ≤ (Fintype.card β : ℝ)*(Fintype.card α : ℝ)*δ := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hc (y : β) : ‖matrixOperator A v y‖ ≤ (Fintype.card α : ℝ)*δ*‖v‖ := by
    change ‖∑ x, A y x*v x‖ ≤ _
    calc
      _ ≤ ∑ x, ‖A y x*v x‖ := norm_sum_le _ _
      _ ≤ ∑ _x : α, δ*‖v‖ := Finset.sum_le_sum (fun x _ => by
        rw [norm_mul]
        exact mul_le_mul (h y x) (PiLp.norm_apply_le v x) (norm_nonneg _) hδ)
      _ = _ := by simp; ring
  calc
    _ ≤ ∑ y, ‖matrixOperator A v y‖ := norm_le_sum _
    _ ≤ ∑ _y : β, (Fintype.card α : ℝ)*δ*‖v‖ := Finset.sum_le_sum (fun y _ => hc y)
    _ = _ := by simp; ring

/-- Operator norm controls every basis matrix entry. -/
theorem entry_norm_le (A : Matrix β α ℂ) (y : β) (x : α) :
    ‖A y x‖ ≤ ‖matrixOperator A‖ := by
  classical
  have hv := (matrixOperator A).le_opNorm (PiLp.single 2 x (1:ℂ))
  have hy := PiLp.norm_apply_le (matrixOperator A (PiLp.single 2 x (1:ℂ))) y
  have he : matrixOperator A (PiLp.single 2 x (1:ℂ)) y = A y x := by
    change (A.mulVec (Pi.single x 1)) y = _
    rw [Matrix.mulVec_single_one]
    rfl
  rw [he] at hy
  simpa using hy.trans hv

theorem matrixOperator_sub (A B : Matrix β α ℂ) :
    matrixOperator (A-B) = matrixOperator A-matrixOperator B := by
  ext v y
  change ((A-B).mulVec v.ofLp) y = _
  rw [Matrix.sub_mulVec]
  rfl

theorem matrixOperator_smul (c : ℂ) (A : Matrix β α ℂ) :
    matrixOperator (c • A) = c • matrixOperator A := by
  ext v y
  change ((c • A).mulVec v.ofLp) y = _
  rw [Matrix.smul_mulVec]
  rfl

/-- Entrywise selection, a wire permutation, and an unchanged-bypass delta.
This includes LiveWireNetwork.Step.matrix for rectangular resources. -/
def placed {m n a b : ℕ} (A : Matrix (Bits n) (Bits m) ℂ)
    (input : Bits a → Bits m) (output : Bits b → Bits n)
    (mask : Bits b → Bits a → Bool) : Matrix (Bits b) (Bits a) ℂ :=
  fun y x => if mask y x then A (output y) (input x) else 0

theorem placed_sub {m n a b : ℕ} (A B : Matrix (Bits n) (Bits m) ℂ)
    (input : Bits a → Bits m) (output : Bits b → Bits n)
    (mask : Bits b → Bits a → Bool) :
    placed (A-B) input output mask = placed A input output mask-placed B input output mask := by
  ext y x
  simp only [placed, Matrix.sub_apply]
  split <;> simp

theorem placed_smul {m n a b : ℕ} (c : ℂ) (A : Matrix (Bits n) (Bits m) ℂ)
    (input : Bits a → Bits m) (output : Bits b → Bits n)
    (mask : Bits b → Bits a → Bool) :
    placed (c • A) input output mask = c • placed A input output mask := by
  ext y x
  simp only [placed, Matrix.smul_apply, smul_eq_mul]
  split <;> simp

/-- Honest dimension loss for completely arbitrary physical input vectors. -/
theorem placed_error {m n a b : ℕ} (A B : Matrix (Bits n) (Bits m) ℂ)
    (input : Bits a → Bits m) (output : Bits b → Bits n)
    (mask : Bits b → Bits a → Bool) :
    ‖matrixOperator (placed A input output mask)-matrixOperator (placed B input output mask)‖ ≤
      (2:ℝ)^(a+b)*‖matrixOperator A-matrixOperator B‖ := by
  rw [← matrixOperator_sub, ← placed_sub, ← matrixOperator_sub]
  have h := matrixOperator_norm_le (placed (A-B) input output mask)
    ‖matrixOperator (A-B)‖ (norm_nonneg _) (by
      intro y x
      simp only [placed]
      split
      · exact entry_norm_le (A-B) _ _
      · simpa using norm_nonneg (matrixOperator (A-B)))
  convert h using 1
  simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_add]
  ring

/-- The norm of the routed target has the same explicit dimension bound. -/
theorem placed_norm {m n a b : ℕ} (A : Matrix (Bits n) (Bits m) ℂ)
    (input : Bits a → Bits m) (output : Bits b → Bits n)
    (mask : Bits b → Bits a → Bool) :
    ‖matrixOperator (placed A input output mask)‖ ≤ (2:ℝ)^(a+b)*‖matrixOperator A‖ := by
  have hz : matrixOperator (0 : Matrix (Bits n) (Bits m) ℂ) = 0 := by
    ext v y
    change ((0 : Matrix (Bits n) (Bits m) ℂ).mulVec v.ofLp) y = 0
    simp
  have hp : placed (0 : Matrix (Bits n) (Bits m) ℂ) input output mask = 0 := by
    ext y x
    simp [placed]
  have hz' : matrixOperator (0 : Matrix (Bits b) (Bits a) ℂ) = 0 := by
    ext v y
    change ((0 : Matrix (Bits b) (Bits a) ℂ).mulVec v.ofLp) y = 0
    simp
  simpa only [hp, hz, hz', sub_zero] using placed_error A 0 input output mask

/-- Link to the existing actual live-wire compiler, with explicit bypass equality. -/
theorem step_matrix_placed {G : Library} {a b : ℕ} (s : LiveWireNetwork.Step G a b) :
    s.compile.matrix = placed s.gadget.matrix
      (fun x => (x ∘ s.inputOrder) ∘ left s.inputs s.bypass)
      (fun y => (y ∘ s.outputOrder) ∘ left s.outputs s.bypass)
      (fun y x => decide ((y ∘ s.outputOrder) ∘ right s.outputs s.bypass =
        (x ∘ s.inputOrder) ∘ right s.inputs s.bypass)) := by
  classical
  rw [LiveWireNetwork.Step.compile_matrix]
  ext y x
  simp only [LiveWireNetwork.Step.matrix, placed, Matrix.one_apply, decide_eq_true_eq]
  split <;> simp_all

/-- Full-input target for an existing live-wire routing step. -/
def stepTarget {G : Library} {a b : ℕ} (s : LiveWireNetwork.Step G a b)
    (M : Matrix (Bits s.outputs) (Bits s.inputs) ℂ) : Matrix (Bits b) (Bits a) ℂ :=
  placed M
    (fun x => (x ∘ s.inputOrder) ∘ left s.inputs s.bypass)
    (fun y => (y ∘ s.outputOrder) ∘ left s.outputs s.bypass)
    (fun y x => decide ((y ∘ s.outputOrder) ∘ right s.outputs s.bypass =
      (x ∘ s.inputOrder) ∘ right s.inputs s.bypass))

/-- The exact same local scalar normalizes the compiled routing step. -/
theorem normalized_step_error {G : Library} {a b : ℕ}
    (s : LiveWireNetwork.Step G a b)
    (M : Matrix (Bits s.outputs) (Bits s.inputs) ℂ) (lam : ℂ) (δ : ℝ)
    (h : ‖lam⁻¹ • operator s.gadget-matrixOperator M‖ ≤ δ) :
    ‖lam⁻¹ • operator s.compile-matrixOperator (stepTarget s M)‖ ≤ (2:ℝ)^(a+b)*δ := by
  change ‖lam⁻¹ • matrixOperator s.compile.matrix-matrixOperator (stepTarget s M)‖ ≤ _
  rw [step_matrix_placed, ← matrixOperator_smul, ← placed_smul]
  apply (placed_error (lam⁻¹ • s.gadget.matrix) M _ _ _).trans
  rw [matrixOperator_smul]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Local target norm at most two becomes an explicit full-space bound. -/
theorem stepTarget_norm_le {G : Library} {a b : ℕ}
    (s : LiveWireNetwork.Step G a b)
    (M : Matrix (Bits s.outputs) (Bits s.inputs) ℂ)
    (h : ‖matrixOperator M‖ ≤ 2) :
    ‖matrixOperator (stepTarget s M)‖ ≤ (2:ℝ)^(a+b+1) := by
  apply (placed_norm M _ _ _).trans
  calc
    _ ≤ (2:ℝ)^(a+b)*2 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [pow_succ]

end AmplitudeNorm.ResourceSimulationPlacement
