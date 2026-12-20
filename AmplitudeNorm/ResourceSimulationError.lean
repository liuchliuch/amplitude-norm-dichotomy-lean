import AmplitudeNorm.ResourceNetworkExtraction
import AmplitudeNorm.ExtractionError

/-! Whole-network normalized error on unrestricted physical inputs. The
network is a typed, acyclic sequence of actual rectangular gadgets, with
all private ancillas initialized initially and postselected only at the end.
Local approximation is not restricted to an encoded sector. -/
noncomputable section
namespace AmplitudeNorm.ResourceSimulationError
open ResourceNetworkMachine

abbrev Space (n : ℕ) := EuclideanSpace ℂ (Bits n)
abbrev Operator (m n : ℕ) := Space m →L[ℂ] Space n

def operator {G : Library} {m n : ℕ} (T : Gadget G m n) : Operator m n :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin T.matrix)

theorem operator_compose {G : Library} {m n p : ℕ} (T : Gadget G m n) (U : Gadget G n p) :
    operator (GadgetComposition.compose T U) = (operator U).comp (operator T) := by
  ext v y
  change ((GadgetComposition.compose T U).matrix.mulVec v.ofLp) y = _
  rw [GadgetComposition.compose_matrix, ← Matrix.mulVec_mulVec]
  rfl

@[simp] theorem operator_identity (G : Library) (n : ℕ) :
    operator (PhysicalCompilerWord.identity G n) = ContinuousLinearMap.id ℂ (Space n) := by
  ext v y
  change ((PhysicalCompilerWord.identity G n).matrix.mulVec v.ofLp) y = _
  rw [PhysicalCompilerWord.identity_matrix, Matrix.one_mulVec]
  rfl

/-- A local ideal operation, its physical implementation, and its exact scalar. -/
structure Stage (G : Library) (m n : ℕ) where
  physical : Gadget G m n
  target : Operator m n
  scalar : ℂ

/-- Every input wire is consumed exactly once by the next layer. Widths may
change, so COPY and rectangular Boolean resources are included. -/
inductive Network (G : Library) : ℕ → ℕ → Type where
  | nil (n : ℕ) : Network G n n
  | cons {m n p : ℕ} (stage : Stage G m n) (rest : Network G n p) : Network G m p

def Network.compile {G : Library} {m n : ℕ} : Network G m n → Gadget G m n
  | .nil n => PhysicalCompilerWord.identity G n
  | .cons s r => GadgetComposition.compose s.physical r.compile

def Network.target {G : Library} {m n : ℕ} : Network G m n → Operator m n
  | .nil _ => ContinuousLinearMap.id ℂ _
  | .cons s r => r.target.comp s.target

def Network.scalar {G : Library} {m n : ℕ} : Network G m n → ℂ
  | .nil _ => 1
  | .cons s r => r.scalar * s.scalar

def Network.length {G : Library} {m n : ℕ} : Network G m n → ℕ
  | .nil _ => 0
  | .cons _ r => r.length+1

def Stage.normalized {G : Library} {m n : ℕ} (s : Stage G m n) : Operator m n :=
  s.scalar⁻¹ • operator s.physical

def Network.normalized {G : Library} {m n : ℕ} (N : Network G m n) : Operator m n :=
  N.scalar⁻¹ • operator N.compile

theorem Network.normalized_nil (G : Library) (n : ℕ) :
    (Network.nil (G := G) n).normalized = ContinuousLinearMap.id ℂ (Space n) := by
  simp [Network.normalized, Network.scalar, Network.compile]

theorem Network.normalized_cons {G : Library} {m n p : ℕ}
    (s : Stage G m n) (r : Network G n p) :
    (Network.cons s r).normalized = r.normalized.comp s.normalized := by
  simp only [Network.normalized, Network.scalar, Network.compile, operator_compose,
    Stage.normalized, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    smul_smul, mul_inv]
  rw [mul_comm r.scalar⁻¹ s.scalar⁻¹]

/-- Explicit local premises, checkable on every physical input. -/
def Network.Good {G : Library} {m n : ℕ} (ε : ℝ) : Network G m n → Prop
  | .nil _ => True
  | .cons s r => s.scalar ≠ 0 ∧ ‖s.target‖ ≤ 2 ∧
      ‖s.normalized-s.target‖ ≤ ε ∧ r.Good ε

theorem Network.scalar_ne_zero {G : Library} {m n : ℕ} (N : Network G m n)
    (ε : ℝ) (h : N.Good ε) : N.scalar ≠ 0 := by
  induction N with
  | nil _ => exact one_ne_zero
  | cons s r ih => exact mul_ne_zero (ih h.2.2.2) h.1

theorem Stage.normalized_norm {G : Library} {m n : ℕ} (s : Stage G m n)
    (ε : ℝ) (he : ε ≤ 1) (ht : ‖s.target‖ ≤ 2) (herr : ‖s.normalized-s.target‖ ≤ ε) :
    ‖s.normalized‖ ≤ 3 := by
  have hn : ‖s.normalized‖ ≤ ‖s.normalized-s.target‖+‖s.target‖ := by
    simpa only [sub_add_cancel] using norm_add_le (s.normalized-s.target) s.target
  linarith

theorem Network.normalized_norm {G : Library} {m n : ℕ} (N : Network G m n)
    (ε : ℝ) (he : ε ≤ 1) (h : N.Good ε) : ‖N.normalized‖ ≤ (3:ℝ)^N.length := by
  induction N with
  | nil n => simpa only [Network.normalized_nil, Network.length, pow_zero] using
      (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℂ (Space n)‖ ≤ 1)
  | cons s r ih =>
    rw [Network.normalized_cons]
    calc
      _ ≤ ‖r.normalized‖*‖s.normalized‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (3:ℝ)^r.length*3 := mul_le_mul (ih h.2.2.2)
        (s.normalized_norm ε he h.2.1 h.2.2.1) (norm_nonneg _) (by positivity)
      _ = (3:ℝ)^(Network.cons s r).length := by simp [Network.length, pow_succ]

/-- A deliberately coarse stable bound avoids any invalid claim that the
normalized approximate maps are contractions. Linear precision in the network
length suffices even under this exponential amplification bound. -/
theorem Network.normalized_error {G : Library} {m n : ℕ} (N : Network G m n)
    (ε : ℝ) (hε : 0 ≤ ε) (he : ε ≤ 1) (h : N.Good ε) :
    ‖N.normalized-N.target‖ ≤ ε*(4:ℝ)^N.length := by
  induction N with
  | nil n => simpa [Network.normalized_nil, Network.target, Network.length] using hε
  | cons s r ih =>
    rw [Network.normalized_cons]
    change ‖r.normalized.comp s.normalized-r.target.comp s.target‖ ≤ _
    have hn : ‖r.normalized‖ ≤ (4:ℝ)^r.length :=
      (r.normalized_norm ε he h.2.2.2).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    have hb := ih h.2.2.2
    calc
      _ ≤ ‖r.normalized‖*‖s.normalized-s.target‖ +
          ‖r.normalized-r.target‖*‖s.target‖ :=
        ExtractionError.composition_error _ _ _ _
      _ ≤ (4:ℝ)^r.length*ε+(ε*(4:ℝ)^r.length)*2 :=
        add_le_add (mul_le_mul hn h.2.2.1 (norm_nonneg _) (by positivity))
          (mul_le_mul hb h.2.1 (norm_nonneg _) (by positivity))
      _ ≤ ε*(4:ℝ)^(Network.cons s r).length := by
        simp only [Network.length, pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤4) r.length]

/-- The result is an operator estimate on the entire Hilbert space, not a
promise about basis inputs or the encoded dual-rail subspace. -/
theorem Network.normalized_error_on_vector {G : Library} {m n : ℕ}
    (N : Network G m n) (ε : ℝ) (hε : 0 ≤ ε) (he : ε ≤ 1) (h : N.Good ε)
    (v : Space m) :
    ‖N.scalar⁻¹ • operator N.compile v-N.target v‖ ≤ ε*(4:ℝ)^N.length*‖v‖ := by
  calc
    _ ≤ ‖N.normalized-N.target‖*‖v‖ := (N.normalized-N.target).le_opNorm v
    _ ≤ _ := mul_le_mul_of_nonneg_right (N.normalized_error ε hε he h) (norm_nonneg _)

/-- Two extra accuracy bits per physical stage suffice globally. -/
theorem Network.dyadic_error {G : Library} {m n : ℕ}
    (N : Network G m n) (p : ℕ) (h : N.Good ((1/2:ℝ)^(2*N.length+p))) :
    ‖N.normalized-N.target‖ ≤ (1/2:ℝ)^p := by
  have hε : (1/2:ℝ)^(2*N.length+p) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  apply (N.normalized_error _ (by positivity) hε h).trans
  have hp : (1/2:ℝ)^(2*N.length)*(4:ℝ)^N.length = 1 := by
    rw [pow_mul, ← mul_pow]
    norm_num
  rw [pow_add]
  nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤1/2) p]

/-- Endpoint amplitude correctness for the exact assembled physical circuit. -/
theorem Network.amplitude_error {G : Library} {m n : ℕ}
    (N : Network G m n) (ε : ℝ) (hε : 0 ≤ ε) (he : ε ≤ 1) (h : N.Good ε)
    (x : Bits m) (y : Bits n) :
    ‖N.scalar⁻¹ * (physicalInstance N.compile x y).amplitude -
      (N.target (PiLp.single 2 x (1:ℂ))) y‖ ≤ ε*(4:ℝ)^N.length := by
  have hv := N.normalized_error_on_vector ε hε he h (PiLp.single 2 x (1:ℂ))
  have hy := PiLp.norm_apply_le (N.scalar⁻¹ • operator N.compile (PiLp.single 2 x (1:ℂ))-
    N.target (PiLp.single 2 x (1:ℂ))) y
  have hx : ‖(PiLp.single 2 x (1:ℂ) : Space m)‖ = 1 := by simp
  rw [hx, mul_one] at hv
  apply (le_trans ?_ hv)
  convert hy using 1
  simp only [instance_amplitude, operator]
  change ‖N.scalar⁻¹*N.compile.matrix y x-(N.target (PiLp.single 2 x (1:ℂ))) y‖ =
    ‖N.scalar⁻¹*(N.compile.matrix.mulVec (Pi.single x 1)) y-(N.target (PiLp.single 2 x (1:ℂ))) y‖
  rw [Matrix.mulVec_single_one]
  rfl

end AmplitudeNorm.ResourceSimulationError
