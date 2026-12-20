import AmplitudeNorm.BooleanResourceBlocksPlacement
import AmplitudeNorm.ResourceSimulationPlacement

/-! Parameterized full-space evaluation and exact scalar accounting for the
fixed primitive blocks. No approximate physical map is treated as a new gate. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.BooleanResourceBlocks
open ResourcePrimitives GadgetTensor ResourceSimulationPlacement

abbrev PrimitiveMatrices := (P : Primitive) →
  Matrix (Bits (2*(shape P).outputs)) (Bits (2*(shape P).inputs)) ℂ

def Block.evaluate (F : PrimitiveMatrices) {m n : ℕ} : Block m n → Matrix (Bits n) (Bits m) ℂ
  | .primitive P => F P
  | .identity _ => 1
  | .tensor A B => matrixTensor (A.evaluate F) (B.evaluate F)
  | .compose A B => B.evaluate F * A.evaluate F
  | .rewire A i o => fun y x => A.evaluate F (y ∘ o) (x ∘ i)

theorem Block.evaluate_target {m n : ℕ} (A : Block m n) :
    A.evaluate (fun P => DualRailResource.encoded (shape P) (ResourcePrimitives.matrix P)) =
      A.semantics := by
  induction A with
  | primitive P => rfl
  | identity n => rfl
  | tensor A B hA hB => simp only [evaluate,Block.semantics,hA,hB]
  | compose A B hA hB => simp only [evaluate,Block.semantics,hA,hB]
  | rewire A i o hA => simp only [evaluate,Block.semantics,hA]

theorem Block.instantiate_evaluate {G : Library}
    (T : (P : Primitive) → Gadget G (2*(shape P).inputs) (2*(shape P).outputs))
    {m n : ℕ} (A : Block m n) :
    (A.instantiate T).matrix = A.evaluate (fun P => (T P).matrix) := by
  induction A with
  | primitive P => rfl
  | identity n => exact GadgetNetwork.identity_matrix G n
  | tensor A B hA hB => rw [Block.instantiate,tensor_matrix,hA,hB]; rfl
  | compose A B hA hB => rw [Block.instantiate,GadgetComposition.compose_matrix,hA,hB]; rfl
  | rewire A i o hA => ext y x; rw [Block.instantiate,LiveWireNetwork.rewire_matrix,hA]; rfl

def Block.scalar (c : Primitive → ℂ) {m n : ℕ} : Block m n → ℂ
  | .primitive P => c P
  | .identity _ => 1
  | .tensor A B => A.scalar c * B.scalar c
  | .compose A B => A.scalar c * B.scalar c
  | .rewire A _ _ => A.scalar c

theorem Block.scalar_eq_prod (c : Primitive → ℂ) {m n : ℕ} (A : Block m n) :
    A.scalar c = (A.primitives.map c).prod := by
  induction A <;> simp_all [scalar,primitives,List.prod_append]

theorem Block.scalar_ne_zero (c : Primitive → ℂ) (hc : ∀ P, c P ≠ 0)
    {m n : ℕ} (A : Block m n) : A.scalar c ≠ 0 := by
  induction A with
  | primitive P => exact hc P
  | identity n => exact one_ne_zero
  | tensor A B hA hB => exact mul_ne_zero hA hB
  | compose A B hA hB => exact mul_ne_zero hA hB
  | rewire A i o hA => exact hA

theorem Block.evaluate_smul (c : Primitive → ℂ) (F : PrimitiveMatrices)
    {m n : ℕ} (A : Block m n) :
    A.evaluate (fun P => c P • F P) = A.scalar c • A.evaluate F := by
  induction A with
  | primitive P => rfl
  | identity n => simp [evaluate,scalar]
  | tensor A B hA hB =>
    simp only [evaluate,scalar,hA,hB]
    ext y x
    simp only [matrixTensor,Matrix.smul_apply,smul_eq_mul]
    ring
  | compose A B hA hB =>
    simp only [evaluate,scalar,hA,hB,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  | rewire A i o hA =>
    ext y x
    simp only [evaluate,scalar,hA,Matrix.smul_apply]

theorem Block.scalar_inv (c : Primitive → ℂ) {m n : ℕ} (A : Block m n) :
    A.scalar (fun P => (c P)⁻¹) = (A.scalar c)⁻¹ := by
  induction A <;> simp_all [scalar,mul_comm]

/-- Normalizing every leaf uses the product of the literal occurrence scalars,
including both COPY occurrences in the Toffoli block. -/
theorem Block.normalized_instantiate {G : Library}
    (T : (P : Primitive) → Gadget G (2*(shape P).inputs) (2*(shape P).outputs))
    (c : Primitive → ℂ) {m n : ℕ} (A : Block m n) :
    (A.scalar c)⁻¹ • (A.instantiate T).matrix =
      A.evaluate (fun P => (c P)⁻¹ • (T P).matrix) := by
  rw [Block.evaluate_smul,Block.scalar_inv,Block.instantiate_evaluate]


/-- A conservative entry bound for any primitive matrices whose entries have
norm at most three. Intermediate summation dimensions are charged explicitly. -/
def Block.entryBound {m n : ℕ} : Block m n → ℕ
  | .primitive _ => 3
  | .identity _ => 1
  | .tensor A B => A.entryBound * B.entryBound
  | .compose (n := k) A B => 2^k * B.entryBound * A.entryBound
  | .rewire A _ _ => A.entryBound

theorem Block.evaluate_entry_bound (F : PrimitiveMatrices)
    (hF : ∀ P y x, ‖F P y x‖ ≤ 3) {m n : ℕ} (A : Block m n)
    (y : Bits n) (x : Bits m) : ‖A.evaluate F y x‖ ≤ A.entryBound := by
  induction A with
  | primitive P => exact hF P y x
  | identity n =>
    classical
    by_cases h : y=x <;> simp [evaluate,entryBound,Matrix.one_apply,h]
  | tensor A B hA hB =>
    change ‖A.evaluate F _ _ * B.evaluate F _ _‖ ≤ (A.entryBound*B.entryBound : ℕ)
    rw [norm_mul,Nat.cast_mul]
    exact mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) (by positivity)
  | @compose m k n A B hA hB =>
    change ‖∑ z : Bits k, B.evaluate F y z * A.evaluate F z x‖ ≤ _
    calc
      _ ≤ ∑ z : Bits k, ‖B.evaluate F y z * A.evaluate F z x‖ := norm_sum_le _ _
      _ ≤ ∑ _z : Bits k, (B.entryBound:ℝ)*A.entryBound := Finset.sum_le_sum (fun z _ => by
        rw [norm_mul]
        exact mul_le_mul (hB _ _) (hA _ _) (norm_nonneg _) (by positivity))
      _ = _ := by simp [entryBound,Bits]; ring
  | rewire A i o hA => exact hA _ _

private theorem mul_entry_error (a b c d : ℂ) :
    ‖a*b-c*d‖ ≤ ‖a-c‖*‖b‖+‖c‖*‖b-d‖ := by
  calc
    _ = ‖(a-c)*b+c*(b-d)‖ := by congr 1; ring
    _ ≤ ‖(a-c)*b‖+‖c*(b-d)‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul,norm_mul]

/-- Entrywise error accumulates through genuine tensor and matrix products.
Both the number of occurrences and every contraction dimension are explicit. -/
theorem Block.evaluate_entry_error (F Q : PrimitiveMatrices) (ε : ℝ) (hε : 0 ≤ ε)
    (hF : ∀ P y x, ‖F P y x‖ ≤ 3) (hQ : ∀ P y x, ‖Q P y x‖ ≤ 3)
    (hE : ∀ P y x, ‖F P y x-Q P y x‖ ≤ ε)
    {m n : ℕ} (A : Block m n) (y : Bits n) (x : Bits m) :
    ‖A.evaluate F y x-A.evaluate Q y x‖ ≤ ε*A.leaves*A.entryBound := by
  induction A with
  | primitive P =>
    simp only [evaluate,leaves,entryBound,Nat.cast_one,Nat.cast_ofNat,mul_one]
    exact (hE P y x).trans (by nlinarith)
  | identity n => simp [evaluate,leaves]
  | tensor A B hA hB =>
    change ‖A.evaluate F _ _ * B.evaluate F _ _ - A.evaluate Q _ _ * B.evaluate Q _ _‖ ≤ _
    calc
      _ ≤ ‖A.evaluate F _ _ - A.evaluate Q _ _‖*‖B.evaluate F _ _‖ +
          ‖A.evaluate Q _ _‖*‖B.evaluate F _ _-B.evaluate Q _ _‖ := mul_entry_error _ _ _ _
      _ ≤ (ε*A.leaves*A.entryBound)*B.entryBound +
          A.entryBound*(ε*B.leaves*B.entryBound) := add_le_add
        (mul_le_mul (hA _ _) (B.evaluate_entry_bound F hF _ _) (norm_nonneg _) (by positivity))
        (mul_le_mul (A.evaluate_entry_bound Q hQ _ _) (hB _ _) (norm_nonneg _) (by positivity))
      _ = _ := by simp only [leaves,entryBound,Nat.cast_add,Nat.cast_mul]; ring
  | @compose m k n A B hA hB =>
    change ‖(∑ z : Bits k, B.evaluate F y z*A.evaluate F z x)-
      ∑ z : Bits k, B.evaluate Q y z*A.evaluate Q z x‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ z : Bits k, ‖B.evaluate F y z*A.evaluate F z x-B.evaluate Q y z*A.evaluate Q z x‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _z : Bits k, ((ε*B.leaves*B.entryBound)*A.entryBound +
          B.entryBound*(ε*A.leaves*A.entryBound)) := Finset.sum_le_sum (fun z _ => by
        apply (mul_entry_error _ _ _ _).trans
        exact add_le_add
          (mul_le_mul (hB _ _) (A.evaluate_entry_bound F hF _ _) (norm_nonneg _) (by positivity))
          (mul_le_mul (B.evaluate_entry_bound Q hQ _ _) (hA _ _) (norm_nonneg _) (by positivity)))
      _ = _ := by simp [leaves,entryBound,Bits]; ring
  | rewire A i o hA => exact hA _ _

theorem Block.evaluate_operator_error (F Q : PrimitiveMatrices) (ε : ℝ) (hε : 0 ≤ ε)
    (hF : ∀ P y x, ‖F P y x‖ ≤ 3) (hQ : ∀ P y x, ‖Q P y x‖ ≤ 3)
    (hE : ∀ P y x, ‖F P y x-Q P y x‖ ≤ ε)
    {m n : ℕ} (A : Block m n) :
    ‖matrixOperator (A.evaluate F-A.evaluate Q)‖ ≤
      (2^n*2^m*A.leaves*A.entryBound : ℕ)*ε := by
  have h := matrixOperator_norm_le (A.evaluate F-A.evaluate Q)
    (ε*A.leaves*A.entryBound) (by positivity) (A.evaluate_entry_error F Q ε hε hF hQ hE)
  calc
    _ ≤ (Fintype.card (Bits n):ℝ)*(Fintype.card (Bits m):ℝ)*(ε*A.leaves*A.entryBound) := h
    _ = _ := by simp [Bits]; ring

/-- The coarse dimension loss costs only forty additional fixed precision bits. -/
theorem block_error_constant (g : Fin 5) :
    2^(2*CountingReferenceGates.arity g)*2^(2*CountingReferenceGates.arity g)*
      (block g).leaves*(block g).entryBound ≤ 2^40 := by
  fin_cases g <;> decide

def targetMatrices : PrimitiveMatrices :=
  fun P => DualRailResource.encoded (shape P) (ResourcePrimitives.matrix P)

theorem encoded_noncode_input {m n : ℕ} (M : Matrix (Bits n) (Bits m) ℂ)
    (y : Bits (2*n)) (x : Bits (2*m)) (hx : ¬ valid x) : encoded M y x = 0 := by
  classical
  have hn (a : Bits m) : x ≠ code a := by
    intro he; exact hx ((valid_iff_range x).mpr ⟨a,he.symm⟩)
  simp [encoded,Matrix.mul_apply,Matrix.conjTranspose_apply,embedding,BooleanResources.functionMatrix,hn]

theorem target_entry_bound (P : Primitive)
    (y : Bits (2*(shape P).outputs)) (x : Bits (2*(shape P).inputs)) :
    ‖targetMatrices P y x‖ ≤ 2 := by
  classical
  change ‖DualRailResource.encoded (shape P) (ResourcePrimitives.matrix P) y x‖ ≤ 2
  rw [primitive_encoded]
  by_cases hx : valid x
  · obtain ⟨a,rfl⟩ := (valid_iff_range x).mp hx
    rw [encoded_code_input]
    split_ifs
    · have h := PiLp.norm_apply_le
        (WithLp.toLp 2 (fun z : DualRailResource.Logical (shape P) =>
          ResourcePrimitives.matrix P z.1 z.2) : EuclideanSpace ℂ (DualRailResource.Logical (shape P)))
        (decode y,a)
      exact h.trans (ResourcePrimitives.frobenius_le_two P)
    · simp
  · rw [encoded_noncode_input _ _ _ hx]; simp

/-- From local full-space operator errors to the complete reference block.
The constant is uniform over all five gates and independent of the physical library. -/
theorem block_operator_error (F : PrimitiveMatrices) (ε : ℝ) (hε : 0 ≤ ε) (he : ε ≤ 1)
    (hE : ∀ P, ‖matrixOperator (F P-targetMatrices P)‖ ≤ ε) (g : Fin 5) :
    ‖matrixOperator ((block g).evaluate F-encoded (CountingReferenceGates.library.matrix g))‖ ≤
      (2:ℝ)^40*ε := by
  have hentry : ∀ P y x, ‖F P y x-targetMatrices P y x‖ ≤ ε :=
    fun P y x => (entry_norm_le (F P-targetMatrices P) y x).trans (hE P)
  have hF : ∀ P y x, ‖F P y x‖ ≤ 3 := by
    intro P y x
    have ht := target_entry_bound P y x
    have hh := hentry P y x
    have hn : ‖F P y x‖ ≤ ‖F P y x-targetMatrices P y x‖+‖targetMatrices P y x‖ := by
      simpa using norm_add_le (F P y x-targetMatrices P y x) (targetMatrices P y x)
    linarith
  have hQ : ∀ P y x, ‖targetMatrices P y x‖ ≤ 3 := fun P y x => (target_entry_bound P y x).trans (by norm_num)
  have hh := (block g).evaluate_operator_error F targetMatrices ε hε hF hQ hentry
  have ht : (block g).evaluate targetMatrices = encoded (CountingReferenceGates.library.matrix g) :=
    (block g).evaluate_target.trans (block_semantics g)
  rw [ht] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ hε
  exact_mod_cast block_error_constant g

/-- The same product scalar normalizes the literal instantiated gadget and
has the required full-space error against the exact Boolean reference gate. -/
theorem block_normalized_operator_error {G : Library}
    (T : (P : Primitive) → Gadget G (2*(shape P).inputs) (2*(shape P).outputs))
    (c : Primitive → ℂ) (ε : ℝ) (hε : 0 ≤ ε) (he : ε ≤ 1)
    (hE : ∀ P, ‖matrixOperator ((c P)⁻¹ • (T P).matrix-targetMatrices P)‖ ≤ ε) (g : Fin 5) :
    ‖matrixOperator ((Block.scalar c (block g))⁻¹ • ((block g).instantiate T).matrix-
      encoded (CountingReferenceGates.library.matrix g))‖ ≤ (2:ℝ)^40*ε := by
  rw [Block.normalized_instantiate]
  exact block_operator_error _ ε hε he hE g


theorem matrixOperator_gadget {G : Library} {m n : ℕ} (T : Gadget G m n) :
    matrixOperator T.matrix = ResourceSimulationError.operator T := by
  ext v y
  rfl

/-- The operator interface used directly by the extracted local compilers. -/
theorem block_normalized_error {G : Library}
    (T : (P : Primitive) → Gadget G (2*(shape P).inputs) (2*(shape P).outputs))
    (c : Primitive → ℂ) (ε : ℝ) (hε : 0 ≤ ε) (he : ε ≤ 1)
    (hE : ∀ P, ‖(c P)⁻¹ • ResourceSimulationError.operator (T P)-
      DualRailResource.encodedOperator (shape P) (ResourcePrimitives.matrix P)‖ ≤ ε) (g : Fin 5) :
    ‖((block g).scalar c)⁻¹ • ResourceSimulationError.operator ((block g).instantiate T)-
      matrixOperator (encoded (CountingReferenceGates.library.matrix g))‖ ≤ (2:ℝ)^40*ε := by
  have h := block_normalized_operator_error T c ε hε he (fun P => ?_) g
  · simpa only [matrixOperator_sub,matrixOperator_smul,matrixOperator_gadget] using h
  · rw [matrixOperator_sub,matrixOperator_smul]
    exact hE P

/-- Forty extra local precision bits suffice for all five reference gates. -/
theorem block_normalized_dyadic_error {G : Library}
    (T : (P : Primitive) → Gadget G (2*(shape P).inputs) (2*(shape P).outputs))
    (c : Primitive → ℂ) (p : ℕ)
    (hE : ∀ P, ‖(c P)⁻¹ • ResourceSimulationError.operator (T P)-
      DualRailResource.encodedOperator (shape P) (ResourcePrimitives.matrix P)‖ ≤ (1/2:ℝ)^(p+40))
    (g : Fin 5) :
    ‖((block g).scalar c)⁻¹ • ResourceSimulationError.operator ((block g).instantiate T)-
      matrixOperator (encoded (CountingReferenceGates.library.matrix g))‖ ≤ (1/2:ℝ)^p := by
  have h := block_normalized_error T c ((1/2:ℝ)^(p+40)) (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) hE g
  apply h.trans
  have hc : (2:ℝ)^40*(1/2:ℝ)^40 = 1 := by rw [← mul_pow]; norm_num
  rw [pow_add]
  calc
    _ = ((2:ℝ)^40*(1/2:ℝ)^40)*(1/2:ℝ)^p := by ring
    _ ≤ (1/2:ℝ)^p := by simp only [hc,one_mul,le_refl]

end AmplitudeNorm.BooleanResourceBlocks
