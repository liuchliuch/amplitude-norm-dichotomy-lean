import AmplitudeNorm.GadgetComposition
import AmplitudeNorm.ProjectiveWords

/-! Literal forward-gadget realization of compiler words. The sector relation
is exact intertwining of actual physical matrices, so no inverse gadget,
formal linear combination, or gate outside the library is introduced. -/
noncomputable section
namespace AmplitudeNorm.PhysicalCompilerWord
open scoped MatrixGroups
variable {G : Library} {k n : ℕ} {α : Type*}

def identity (G : Library) (k : ℕ) : Gadget G k k where
  width := k
  circuit := []
  inputPorts := Function.Embedding.refl _
  outputPorts := Function.Embedding.refl _
  initialBits := fun _ => false
  finalBits := fun _ => false

@[simp] theorem identity_matrix : (identity G k).matrix = 1 := by
  have hf (x : Bits k) : fillPorts (Function.Embedding.refl (Fin k)) (fun _ => false) x = x := by
    funext i
    exact fillPorts_on_port _ _ x i
  ext y x
  simp [identity, Gadget.matrix, Circuit.amplitude, hf]

def compile (letters : α → Gadget G k k) : List α → Gadget G k k
  | [] => identity G k
  | i :: w => GadgetComposition.compose (compile letters w) (letters i)

 theorem compile_matrix (letters : α → Gadget G k k) (w : List α) :
    (compile letters w).matrix = (w.map (fun i => (letters i).matrix)).prod := by
  induction w with
  | nil => simp [compile]
  | cons i w ih => simp [compile, GadgetComposition.compose_matrix, ih]

 theorem compile_length (letters : α → Gadget G k k) (w : List α) :
    (compile letters w).circuit.length = (w.map (fun i => (letters i).circuit.length)).sum := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change (GadgetComposition.compose (compile letters w) (letters i)).circuit.length = _
    rw [GadgetComposition.compose_length (compile letters w) (letters i), ih]
    simp [Nat.add_comm]

 theorem compile_width (letters : α → Gadget G k k) (w : List α) :
    (compile letters w).width = k + (w.map (fun i => (letters i).width)).sum := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [compile, ih]; omega

 theorem compile_length_bound (letters : α → Gadget G k k) (L : ℕ)
    (hL : ∀ i, (letters i).circuit.length ≤ L) (w : List α) :
    (compile letters w).circuit.length ≤ L * w.length := by
  rw [compile_length]
  induction w with
  | nil => simp
  | cons i w ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; nlinarith [hL i]

/-- The sector embedding need not be a physical gate: it is only used to
state the exact invariant-sector matrix identity. -/
theorem compile_sector (letters : α → Gadget G k k)
    (embed : Matrix (Bits k) (Option (Fin n)) ℂ)
    (A : α → Matrix (Option (Fin n)) (Option (Fin n)) ℂ) (μ : α → ℂ)
    (hsector : ∀ i, (letters i).matrix * embed = μ i • (embed * A i)) (w : List α) :
    (compile letters w).matrix * embed =
      (w.map μ).prod • (embed * ProjectiveWords.matrixWord A w) := by
  induction w with
  | nil => simp [compile, ProjectiveWords.matrixWord]
  | cons i w ih =>
    rw [compile, GadgetComposition.compose_matrix, Matrix.mul_assoc, ih,
      Matrix.mul_smul, ← Matrix.mul_assoc, hsector, Matrix.smul_mul]
    simp only [List.map_cons, List.prod_cons, ProjectiveWords.matrixWord, smul_smul, Matrix.mul_assoc]
    rw [mul_comm]

 theorem normalization_product_ne_zero (μ : α → ℂ) (hμ : ∀ i, μ i ≠ 0) (w : List α) :
    (w.map μ).prod ≠ 0 := by
  induction w with
  | nil => simp
  | cons i w ih => simpa using mul_ne_zero (hμ i) ih

 theorem normalization_product_algebraic (μ : α → ℂ) (hμ : ∀ i, IsAlgebraic ℚ (μ i)) (w : List α) :
    IsAlgebraic ℚ (w.map μ).prod := by
  induction w with
  | nil => simpa using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))
  | cons i w ih => simpa using (hμ i).mul ih

/-- The actual physical output contains both the product of fixed physical
normalizations and the variable projective first-coordinate product. -/
theorem physical_output (letters : α → Gadget G k k)
    (embed : Matrix (Bits k) (Option (Fin n)) ℂ)
    (A : α → Matrix (Option (Fin n)) (Option (Fin n)) ℂ) (μ : α → ℂ)
    (hsector : ∀ i, (letters i).matrix * embed = μ i • (embed * A i))
    {B' : Set (Fin n → ℂ)} (hzero : (0 : Fin n → ℂ) ∈ B')
    (hinv : ∀ i x, x ∈ B' → ProjectiveWords.action (A i) x ∈ B')
    (hden : ∀ i x, x ∈ B' → ProjectiveWords.denominator (A i) x ≠ 0)
    (w : List α) :
    (compile letters w).matrix.mulVec (embed.mulVec (Pi.single none 1)) =
      ((w.map μ).prod * ContractingWords.scalarProduct
        (fun i => ProjectiveWords.action (A i)) (fun i => ProjectiveWords.denominator (A i)) w 0) •
        embed.mulVec (ProjectiveWords.chart (ContractingWords.word (fun i => ProjectiveWords.action (A i)) w 0)) := by
  rw [Matrix.mulVec_mulVec, compile_sector letters embed A μ hsector, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, ProjectiveWords.matrixWord_basis A hzero hinv hden,
    Matrix.mulVec_smul, smul_smul]

/-- Forward invariance makes every denominator in the emitted word nonzero. -/
theorem variable_scalar_ne_zero
    (A : α → Matrix (Option (Fin n)) (Option (Fin n)) ℂ)
    {B' : Set (Fin n → ℂ)}
    (hinv : ∀ i x, x ∈ B' → ProjectiveWords.action (A i) x ∈ B')
    (hden : ∀ i x, x ∈ B' → ProjectiveWords.denominator (A i) x ≠ 0)
    (w : List α) {x : Fin n → ℂ} (hx : x ∈ B') :
    ContractingWords.scalarProduct (fun i => ProjectiveWords.action (A i))
      (fun i => ProjectiveWords.denominator (A i)) w x ≠ 0 := by
  induction w with
  | nil => simp [ContractingWords.scalarProduct]
  | cons i w ih =>
    exact mul_ne_zero (hden i _ (ContractingWords.word_mem hinv w hx)) ih

/-- Both the fixed physical normalization and the variable chart normalization
are nonzero. Thus division by the compiler scalar is legitimate. -/
theorem physical_scalar_ne_zero
    (A : α → Matrix (Option (Fin n)) (Option (Fin n)) ℂ)
    (μ : α → ℂ) (hμ : ∀ i, μ i ≠ 0)
    {B' : Set (Fin n → ℂ)} (hzero : (0 : Fin n → ℂ) ∈ B')
    (hinv : ∀ i x, x ∈ B' → ProjectiveWords.action (A i) x ∈ B')
    (hden : ∀ i x, x ∈ B' → ProjectiveWords.denominator (A i) x ≠ 0)
    (w : List α) :
    (w.map μ).prod * ContractingWords.scalarProduct
      (fun i => ProjectiveWords.action (A i))
      (fun i => ProjectiveWords.denominator (A i)) w 0 ≠ 0 :=
  mul_ne_zero (normalization_product_ne_zero μ hμ w)
    (variable_scalar_ne_zero A hinv hden w hzero)

theorem matrixWord_algebraic
    (A : α → Matrix (Option (Fin n)) (Option (Fin n)) ℂ)
    (hA : ∀ i j k, IsAlgebraic ℚ (A i j k)) (w : List α) :
    ∀ j k, IsAlgebraic ℚ (ProjectiveWords.matrixWord A w j k) := by
  induction w with
  | nil =>
    intro j k
    simp only [ProjectiveWords.matrixWord, Matrix.one_apply]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  | cons i w ih =>
    intro j k
    simp only [ProjectiveWords.matrixWord, Matrix.mul_apply]
    have hf : ∀ s : Finset (Option (Fin n)),
        IsAlgebraic ℚ (∑ a ∈ s, A i j a * ProjectiveWords.matrixWord A w a k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ))
      | @insert a s ha hs =>
        rw [Finset.sum_insert ha]
        exact ((hA i j a).mul (ih a k)).add hs
    exact hf Finset.univ

/-- The variable scalar equals an actual entry of the matrix word; hence it
is algebraic, even though its definition follows intermediate chart states. -/
theorem variable_scalar_algebraic
    (A : α → Matrix (Option (Fin n)) (Option (Fin n)) ℂ)
    (hA : ∀ i j k, IsAlgebraic ℚ (A i j k))
    {B' : Set (Fin n → ℂ)} (hzero : (0 : Fin n → ℂ) ∈ B')
    (hinv : ∀ i x, x ∈ B' → ProjectiveWords.action (A i) x ∈ B')
    (hden : ∀ i x, x ∈ B' → ProjectiveWords.denominator (A i) x ≠ 0)
    (w : List α) :
    IsAlgebraic ℚ (ContractingWords.scalarProduct
      (fun i => ProjectiveWords.action (A i))
      (fun i => ProjectiveWords.denominator (A i)) w 0) := by
  have he := congrFun (ProjectiveWords.matrixWord_basis A hzero hinv hden w) none
  simp only [Matrix.mulVec_single_one, Pi.smul_apply, ProjectiveWords.chart, smul_eq_mul,
    mul_one] at he
  rw [← he]
  exact matrixWord_algebraic A hA w none none

end AmplitudeNorm.PhysicalCompilerWord
