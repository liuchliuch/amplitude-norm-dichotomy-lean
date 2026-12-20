import AmplitudeNorm.DualRailResource
import AmplitudeNorm.LiveWireNetwork
import AmplitudeNorm.PhysicalExtraction
import AmplitudeNorm.FixedField

/-! Literal forward odd-cap extraction of the fixed six-rail resources.
Only tensoring actual gadgets, boundary reordering, and basis pinning are used. -/
noncomputable section
namespace AmplitudeNorm.DualRailResource
open scoped BigOperators
open CircuitTensor GadgetTensor LiveWireNetwork

abbrev inputCode (s : Shape) : Bits s.inputs → Bits (2*s.inputs) :=
  match s with
  | .unary => fun a => ![a 0, !a 0]
  | .copy => fun a => ![a 0, !a 0]
  | .binary => fun a => ![a 0, !a 0, a 1, !a 1]

abbrev outputCode (s : Shape) : Bits s.outputs → Bits (2*s.outputs) :=
  match s with
  | .unary => fun b => ![b 0, !b 0]
  | .copy => fun b => ![b 0, !b 0, b 1, !b 1]
  | .binary => fun b => ![b 0, !b 0]

theorem inputCode_injective (s : Shape) : Function.Injective (inputCode s) := by
  intro a b h
  funext i
  cases s <;> fin_cases i
  all_goals first | exact congrFun h 0 | exact congrFun h 2

theorem outputCode_injective (s : Shape) : Function.Injective (outputCode s) := by
  intro a b h
  funext i
  cases s <;> fin_cases i
  all_goals first | exact congrFun h 0 | exact congrFun h 2

private def unaryRouting : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective ![0,1,2,6,3,7,4,5] (by decide)
private def copyRouting : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective ![0,1,2,3,4,6,5,7] (by decide)
private def binaryRouting : Equiv.Perm (Fin 10) :=
  Equiv.ofBijective ![0,1,2,6,3,7,4,8,5,9] (by decide)

/-- The fixed extraction gate list consists solely of copies of beta. -/
def extractor {G : Library} (s : Shape) (β : Gadget G 2 0) :
    Gadget G (6+2*s.inputs) (2*s.outputs) :=
  match s with
  | .unary => (show Gadget G 8 2 from reindex
      (tensor (GadgetNetwork.identity G 2)
        (tensor β (tensor β (postselect G ![false,true])))) unaryRouting (Equiv.refl _))
  | .copy => (show Gadget G 8 4 from reindex
      (tensor (GadgetNetwork.identity G 4) (tensor β β)) copyRouting (Equiv.refl _))
  | .binary => (show Gadget G 10 2 from reindex
      (tensor (GadgetNetwork.identity G 2) (tensor β (tensor β (tensor β β))))
      binaryRouting (Equiv.refl _))

/-- Its cost is two cap copies per logical input, with no hidden inverse gates. -/
theorem extractor_length {G : Library} (s : Shape) (β : Gadget G 2 0) :
    (extractor s β).circuit.length = 2*s.inputs*β.circuit.length := by
  cases s <;>
    simp only [extractor, reindex, tensor_length]
  all_goals simp [postselect, GadgetNetwork.identity, Shape.inputs]
  all_goals omega

/-- The supplied odd cap is an actual physical effect, not a formal tensor. -/
def IsOddCap {G : Library} (β : Gadget G 2 0) (c d : ℂ) : Prop :=
  ∀ x, β.matrix Fin.elim0 x = DualRail.oddCap c d (x 0,x 1)

private theorem pair_cap_bits (c d : ℂ) (a : Bool) (x : Bits 2) :
    DualRail.oddCap c d (!a,x 0) * DualRail.oddCap c d (a,x 1) =
      if x = ![a,!a] then c*d else 0 := by
  have he : (x 0,x 1) = DualRail.encode a ↔ x = ![a,!a] := by
    constructor
    · intro h; funext i; fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · intro h; simp [h,DualRail.encode]
  simpa only [DualRail.pairCap, DualRail.reference, he] using
    DualRail.pairCap_reference c d a (x 0,x 1)

private theorem pair_cap_raw (c d : ℂ) (a u v : Bool) :
    DualRail.oddCap c d (!a,u) * DualRail.oddCap c d (a,v) =
      if u = a ∧ v = !a then c*d else 0 := by
  cases a <;> cases u <;> cases v <;> simp [DualRail.oddCap, mul_comm]

private theorem four_cap_raw (c d : ℂ) (a b u v w t : Bool) :
    DualRail.oddCap c d (!a,u) * (DualRail.oddCap c d (a,v) *
      (DualRail.oddCap c d (!b,w) * DualRail.oddCap c d (b,t))) =
      if u = a ∧ v = !a ∧ w = b ∧ t = !b then (c*d)^2 else 0 := by
  rw [← mul_assoc, pair_cap_raw, pair_cap_raw]
  by_cases h : u = a ∧ v = !a <;> by_cases k : w = b ∧ t = !b
  all_goals simp [h,k, pow_two]

/-- Matrix coefficient of the literal extractor on every physical data string. -/
theorem extractor_basis {G : Library} (s : Shape) (β : Gadget G 2 0)
    (c d : ℂ) (hβ : IsOddCap β c d) (z : Logical s)
    (y : Bits (2*s.outputs)) (x : Bits (2*s.inputs)) :
    (extractor s β).matrix y (join (basisWord s z) x) =
      if y = outputCode s z.1 ∧ x = inputCode s z.2 then (c*d)^s.inputs else 0 := by
  classical
  have hb : ∀ e x, β.matrix e x = DualRail.oddCap c d (x 0,x 1) := by
    intro e x
    rw [Subsingleton.elim e Fin.elim0]
    exact hβ x
  cases s
  all_goals simp only [extractor, reindex_matrix, tensor_matrix, matrixTensor,
      GadgetNetwork.identity_matrix, Matrix.one_apply, hb, postselect_matrix]
  all_goals simp [Function.comp_def, unaryRouting, copyRouting, binaryRouting,
    left, right, join, basisWord, outputCode, inputCode,
    funext_iff, Fin.forall_fin_succ, Shape.inputs, Shape.outputs, Fin.append,
    Fin.addCases, Equiv.refl]
  all_goals first | rw [four_cap_raw] | rw [pair_cap_raw]
  all_goals simp only [ite_and]

/-- The zero extension to the entire physical input and output spaces. -/
def encoded (s : Shape) (M : Operator s) :
    Matrix (Bits (2*s.outputs)) (Bits (2*s.inputs)) ℂ :=
  fun y x => ∑ z : Logical s,
    if y = outputCode s z.1 ∧ x = inputCode s z.2 then M z.1 z.2 else 0

def inputEmbedding (s : Shape) : Matrix (Bits (2*s.inputs)) (Bits s.inputs) ℂ :=
  fun x a => if x = inputCode s a then 1 else 0

def outputEmbedding (s : Shape) : Matrix (Bits (2*s.outputs)) (Bits s.outputs) ℂ :=
  fun y b => if y = outputCode s b then 1 else 0

/-- These are precisely the computational dual-rail J tensor powers. -/
theorem encoded_eq (s : Shape) (M : Operator s) :
    encoded s M = outputEmbedding s * M * (inputEmbedding s).conjTranspose := by
  classical
  ext y x
  simp only [encoded, Fintype.sum_prod_type, Matrix.mul_apply,
    Matrix.conjTranspose_apply, outputEmbedding, inputEmbedding, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hy : y = outputCode s a <;> by_cases hx : x = inputCode s b <;> simp [hy,hx]

theorem inputEmbedding_isometry (s : Shape) :
    (inputEmbedding s).conjTranspose * inputEmbedding s = 1 := by
  classical
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, inputEmbedding]
  simp [Matrix.one_apply, (inputCode_injective s).eq_iff, eq_comm]

theorem outputEmbedding_isometry (s : Shape) :
    (outputEmbedding s).conjTranspose * outputEmbedding s = 1 := by
  classical
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, outputEmbedding]
  simp [Matrix.one_apply, (outputCode_injective s).eq_iff, eq_comm]

/-- Exact normalized resource identity, valid on all physical basis inputs. -/
theorem extraction_certificate {G : Library} (s : Shape) (M : Operator s)
    (β : Gadget G 2 0) (c d : ℂ) (hβ : IsOddCap β c d) :
    PhysicalExtraction.gadgetExtracted (extractor s β) (WithLp.toLp 2 (target s M)) =
      kappa s M c d • encoded s M := by
  classical
  ext y x
  simp only [PhysicalExtraction.gadgetExtracted, PhysicalExtraction.extracted,
    target, raw, Matrix.smul_apply, smul_eq_mul, encoded,
    Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  simp only [ite_div, zero_div, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [extractor_basis s β c d hβ]
  by_cases h : y = outputCode s z.1 ∧ x = inputCode s z.2
  · simp [h,kappa]; ring
  · simp [h]

/-- The target map as a continuous linear operator on the full physical space. -/
def encodedOperator (s : Shape) (M : Operator s) :
    EuclideanSpace ℂ (Bits (2*s.inputs)) →L[ℂ] EuclideanSpace ℂ (Bits (2*s.outputs)) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (encoded s M))

/-- The exact certificate in the API used by both scalar-controlled resource compilers. -/
theorem extraction_operator {G : Library} (s : Shape) (M : Operator s)
    (β : Gadget G 2 0) (c d : ℂ) (hβ : IsOddCap β c d) :
    PhysicalExtraction.gadgetOperator (extractor s β) (WithLp.toLp 2 (target s M)) =
      kappa s M c d • encodedOperator s M := by
  ext v y
  change ((PhysicalExtraction.gadgetExtracted (extractor s β)
    (WithLp.toLp 2 (target s M))).mulVec v) y =
      (kappa s M c d) * ((encoded s M).mulVec v) y
  rw [extraction_certificate s M β c d hβ]
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- The literal physical gadget acts on the resource tensor every arbitrary data
vector exactly as kappa times J_out M J_in dagger, including noncode components. -/
theorem extraction_full_input {G : Library} (s : Shape) (M : Operator s)
    (β : Gadget G 2 0) (c d : ℂ) (hβ : IsOddCap β c d)
    (v : EuclideanSpace ℂ (Bits (2*s.inputs))) :
    Matrix.toEuclideanLin (extractor s β).matrix
      (PhysicalExtraction.reindex (PhysicalExtraction.bitsEquiv 6 (2*s.inputs))
        (PhysicalExtraction.tensor (WithLp.toLp 2 (target s M)) v)) =
      kappa s M c d • Matrix.toEuclideanLin
        (outputEmbedding s * M * (inputEmbedding s).conjTranspose) v := by
  have h := congrArg (fun L => L v) (extraction_operator s M β c d hβ)
  change Matrix.toEuclideanLin
    (PhysicalExtraction.gadgetExtracted (extractor s β) (WithLp.toLp 2 (target s M))) v =
      kappa s M c d • Matrix.toEuclideanLin (encoded s M) v at h
  unfold PhysicalExtraction.gadgetExtracted at h
  have hx := PhysicalExtraction.extracted_apply
    (fun y (ax : Bits 6 × Bits (2*s.inputs)) => (extractor s β).matrix y (join ax.1 ax.2))
    (WithLp.toLp 2 (target s M)) v
  have hr := PhysicalExtraction.reindex_matrix_apply
    (PhysicalExtraction.bitsEquiv 6 (2*s.inputs)) (extractor s β).matrix
    (PhysicalExtraction.tensor (WithLp.toLp 2 (target s M)) v)
  rw [← encoded_eq]
  exact hr.symm.trans (hx.symm.trans h)

theorem encoded_noncode_input (s : Shape) (M : Operator s)
    (x : Bits (2*s.inputs)) (hx : x ∉ Set.range (inputCode s))
    (y : Bits (2*s.outputs)) : encoded s M y x = 0 := by
  apply Finset.sum_eq_zero
  intro z hz
  exact ite_eq_right (not_and.mpr (fun _ h => hx ⟨z.2,h.symm⟩))

/-- The cap coefficients are algebraic because the cap is an actual G gadget. -/
theorem oddCap_algebraic {G : Library} (β : Gadget G 2 0) (c d : ℂ)
    (hβ : IsOddCap β c d) : IsAlgebraic ℚ c ∧ IsAlgebraic ℚ d := by
  constructor
  · have h := β.matrix_isAlgebraic Fin.elim0 ![false,true]
    simpa [hβ _,DualRail.oddCap] using h
  · have h := β.matrix_isAlgebraic Fin.elim0 ![true,false]
    simpa [hβ _,DualRail.oddCap] using h

/-- Complete fixed six-rail resource certificate, with no normalization premise
and no physical extraction premise beyond the actual odd cap. -/
theorem resource_certificate {G : Library} (s : Shape) (M : Operator s)
    (hM : M ≠ 0) (hMa : ∀ y x, IsAlgebraic ℚ (M y x))
    (hMr : ∀ y x, (M y x).im = 0)
    (β : Gadget G 2 0) (c d : ℂ) (hβ : IsOddCap β c d) (hcd : c*d ≠ 0) :
    (∀ w, IsAlgebraic ℚ (target s M w)) ∧
    (∀ w, (target s M w).im = 0) ∧
    ‖(WithLp.toLp 2 (target s M) : EuclideanSpace ℂ (Bits 6))‖ = 1 ∧
    (∀ w, target s M w ≠ 0 → SelectedSectorWords.weight w = 3) ∧
    kappa s M c d ≠ 0 ∧ IsAlgebraic ℚ (kappa s M c d) ∧
    PhysicalExtraction.gadgetOperator (extractor s β) (WithLp.toLp 2 (target s M)) =
      kappa s M c d • encodedOperator s M := by
  obtain ⟨hc,hd⟩ := oddCap_algebraic β c d hβ
  exact ⟨target_algebraic s M hMa, target_real s M hMr,
    target_normalized s M hM, target_support s M,
    kappa_ne_zero s M hM c d hcd, kappa_algebraic s M hMa c d hc hd,
    extraction_operator s M β c d hβ⟩

end AmplitudeNorm.DualRailResource
