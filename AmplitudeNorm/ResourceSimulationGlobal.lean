import AmplitudeNorm.ResourceSimulationBlocks
import AmplitudeNorm.ResourceSimulationQuery
import AmplitudeNorm.BooleanResourceBlocksEvaluation

/-! A genuine polynomial-time whole-reference simulation, with full physical
operator error and an explicit polynomial unary precision schedule. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.ResourceSimulationGlobal
open PlanarHom Complexity ResourcePrimitives ResourcePrimitiveCompiler
open ResourceNetworkMachine ResourceSimulationError ResourceSimulationPlacement
open BooleanResourceBlocks CircuitUnitarity RelationalOracle

abbrev Compilers (G : Library) := (P : Primitive) → Dyadic G (shape P) (ResourcePrimitives.matrix P)
abbrev Reference := CountingReferenceGates.library

private theorem matrixOperator_mul {m n k : ℕ}
    (A : Matrix (Bits k) (Bits n) ℂ) (B : Matrix (Bits n) (Bits m) ℂ) :
    matrixOperator (A*B)=(matrixOperator A).comp (matrixOperator B) := by
  ext v y
  change ((A*B).mulVec v.ofLp) y = _
  rw [← Matrix.mulVec_mulVec]
  rfl

private theorem matrixOperator_one (n : ℕ) :
    matrixOperator (1 : QMatrix n)=ContinuousLinearMap.id ℂ (Space n) := by
  ext v y
  change ((1 : QMatrix n).mulVec v.ofLp) y = _
  simp

private theorem lift_as_placed {m w : ℕ} (e : Fin m ↪ Fin w) (A : QMatrix m) :
    liftMatrix e A = placed A (fun x => x ∘ e) (fun y => y ∘ e)
      (fun y x => decide (SameOutside e y x)) := by
  classical
  ext y x
  simp [liftMatrix,placed]

theorem lifted_error {m w : ℕ} (e : Fin m ↪ Fin w) (A B : QMatrix m) :
    ‖matrixOperator (liftMatrix e A)-matrixOperator (liftMatrix e B)‖ ≤
      (2:ℝ)^(2*w)*‖matrixOperator A-matrixOperator B‖ := by
  simpa only [lift_as_placed,two_mul] using
    placed_error A B (fun x => x ∘ e) (fun y => y ∘ e)
      (fun y x => decide (SameOutside e y x))

private theorem lift_smul {m w : ℕ} (e : Fin m ↪ Fin w) (c : ℂ) (A : QMatrix m) :
    liftMatrix e (c • A)=c • liftMatrix e A := by
  classical
  ext y x
  simp only [liftMatrix,Matrix.smul_apply,smul_eq_mul]
  split <;> simp

/-- A uniform fixed ideal block norm bound, obtained from literal finite sums. -/
theorem target_block_norm (g : Fin 5) :
    ‖matrixOperator (encoded (Reference.matrix g))‖ ≤ (2:ℝ)^40 := by
  have hb := (block g).evaluate_entry_bound targetMatrices
    (fun P y x => (target_entry_bound P y x).trans (by norm_num))
  have ht : (block g).evaluate targetMatrices=encoded (Reference.matrix g) :=
    (block g).evaluate_target.trans (block_semantics g)
  rw [ht] at hb
  have h := matrixOperator_norm_le (encoded (Reference.matrix g)) ((block g).entryBound:ℝ)
    (by positivity) hb
  apply h.trans
  have hc : 2^(2*CountingReferenceGates.arity g)*2^(2*CountingReferenceGates.arity g)*
      (block g).entryBound ≤ 2^40 := by fin_cases g <;> decide
  simpa [Bits,Reference] using (show
    (2^(2*CountingReferenceGates.arity g)*2^(2*CountingReferenceGates.arity g)*
      (block g).entryBound : ℝ) ≤ (2:ℝ)^40 from by exact_mod_cast hc)

def blockScalar {G : Library} (C : Compilers G) (d : ℕ) (g : Fin 5) : ℂ :=
  (block g).scalar (fun P => ((C P).scalar d : ℂ))

theorem blockScalar_ne_zero {G : Library} (C : Compilers G) (d : ℕ) (g : Fin 5) :
    blockScalar C d g ≠ 0 := by
  apply Block.scalar_ne_zero
  intro P h
  exact (C P).scalar_ne_zero d (Subtype.ext h)

def stage {G : Library} (C : Compilers G) (d : ℕ) {w : ℕ}
    (g : PlacedGate Reference w) : Stage G (2*w) (2*w) where
  physical := placeOn ((ResourceSimulationBlocks.dyadicGateFamily C).physical g.gate d)
    (doublePorts g.wires)
  target := matrixOperator (idealPlaced g)
  scalar := blockScalar C d g.gate

def network {G : Library} (C : Compilers G) (d : ℕ) {w : ℕ} :
    Circuit Reference w → Network G (2*w) (2*w)
  | [] => .nil _
  | g::gs => .cons (stage C d g) (network C d gs)

def totalScalar {G : Library} (C : Compilers G) (d : ℕ) {w : ℕ} (L : Circuit Reference w) : ℂ :=
  (L.map (fun g => blockScalar C d g.gate)).prod

@[simp] theorem network_length {G : Library} (C : Compilers G) (d : ℕ) {w : ℕ}
    (L : Circuit Reference w) : (network C d L).length=L.length := by
  induction L <;> simp_all [network,Network.length]

theorem network_scalar {G : Library} (C : Compilers G) (d : ℕ) {w : ℕ}
    (L : Circuit Reference w) : (network C d L).scalar=totalScalar C d L := by
  induction L <;> simp_all [network,Network.scalar,totalScalar,stage,mul_comm]

theorem network_target {G : Library} (C : Compilers G) (d : ℕ) {w : ℕ}
    (L : Circuit Reference w) : (network C d L).target=matrixOperator (idealCircuit L) := by
  induction L with
  | nil => exact (matrixOperator_one _).symm
  | cons g gs ih => simp only [network,Network.target,ih,idealCircuit,stage,matrixOperator_mul]

theorem network_matrix {G : Library} (C : Compilers G) (d : ℕ) {w : ℕ}
    (L : Circuit Reference w) : (network C d L).compile.matrix =
      squareMatrix (L.map (fun g => (stage C d g).physical)) := by
  induction L with
  | nil => exact PhysicalCompilerWord.identity_matrix
  | cons g gs ih => simp only [network,Network.compile,GadgetComposition.compose_matrix,ih,
      List.map_cons,squareMatrix,List.foldr_cons]

theorem stage_norm {G : Library} (C : Compilers G) (d : ℕ) {w : ℕ}
    (g : PlacedGate Reference w) : ‖(stage C d g).target‖ ≤ (2:ℝ)^(4*w+40) := by
  change ‖matrixOperator (liftMatrix (doublePorts g.wires) (encoded (Reference.matrix g.gate)))‖ ≤ _
  rw [lift_as_placed]
  have h := placed_norm (encoded (Reference.matrix g.gate))
    (fun x => x ∘ doublePorts g.wires) (fun y => y ∘ doublePorts g.wires)
    (fun y x => decide (SameOutside (doublePorts g.wires) y x))
  apply h.trans
  calc
    _ ≤ (2:ℝ)^(2*w+2*w)*(2:ℝ)^40 :=
      mul_le_mul_of_nonneg_left (target_block_norm g.gate) (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- Placement consumes four bits per logical live wire, in addition to the
forty fixed bits for the constant Boolean blocks. -/
theorem stage_error {G : Library} (C : Compilers G) (p : ℕ) {w : ℕ}
    (g : PlacedGate Reference w) :
    ‖(stage C (4*w+p+40) g).normalized-(stage C (4*w+p+40) g).target‖ ≤ (1/2:ℝ)^p := by
  let d := 4*w+p+40
  have hb := block_normalized_dyadic_error (fun P => (C P).physical d)
    (fun P => ((C P).scalar d : ℂ)) (4*w+p) (fun P => (C P).error d) g.gate
  have hp := lifted_error (doublePorts g.wires)
    ((blockScalar C d g.gate)⁻¹ • ((ResourceSimulationBlocks.dyadicGateFamily C).physical g.gate d).matrix)
    (encoded (Reference.matrix g.gate))
  rw [lift_smul,matrixOperator_smul,← placeOn_matrix_lift,matrixOperator_gadget] at hp
  have hlocal : ‖matrixOperator ((blockScalar C d g.gate)⁻¹ •
      ((ResourceSimulationBlocks.dyadicGateFamily C).physical g.gate d).matrix)-
      matrixOperator (encoded (Reference.matrix g.gate))‖ ≤ (1/2:ℝ)^(4*w+p) := by
    simpa only [matrixOperator_smul,matrixOperator_gadget,blockScalar,
      ResourceSimulationBlocks.dyadicGateFamily,ResourceSimulationBlocks.gateFamily] using hb
  apply hp.trans
  calc
    _ ≤ (2:ℝ)^(2*(2*w))*(1/2:ℝ)^(4*w+p) :=
      mul_le_mul_of_nonneg_left hlocal (by positivity)
    _ = _ := by rw [show 2*(2*w)=4*w by omega]; exact dyadic_lifting_budget _ _

/-- A polynomial in unary precision, materialized source width, and gate count. -/
def precision (p w length : ℕ) : ℕ := 4*w+((4*w+41)*length+p)+40

theorem network_bounded {G : Library} (C : Compilers G) (p w length : ℕ)
    (L : Circuit Reference w) :
    (network C (precision p w length) L).Bounded ((2:ℝ)^(4*w+40))
      ((1/2:ℝ)^((4*w+41)*length+p)) := by
  induction L with
  | nil => trivial
  | cons g gs ih =>
    exact ⟨blockScalar_ne_zero C _ g.gate,stage_norm C _ g,stage_error C _ g,ih⟩

/-- The error estimate holds on the entire physical Hilbert space. -/
theorem network_error {G : Library} (C : Compilers G) (p : ℕ) {w : ℕ}
    (L : Circuit Reference w) :
    ‖(network C (precision p w L.length) L).normalized-
      matrixOperator (idealCircuit L)‖ ≤ (1/2:ℝ)^p := by
  rw [← network_target]
  apply Network.bounded_dyadic_error _ (4*w+40) p
  simpa only [network_length,Nat.add_assoc] using network_bounded C p w L.length L


/-- Source width is counted from its materialized endpoint bits, not expanded
from an untrusted binary width field. -/
def depth (p : ℕ) (I : Instance Reference) : ℕ := precision p I.width I.circuit.length

theorem fp_depth : FP (BitEncoding.unaryNat.prod (circuitCodec Reference))
    BitEncoding.unaryNat (fun q => depth q.1 q.2) := by
  open PairProjectionMachines in
  let e := BitEncoding.unaryNat.prod (circuitCodec Reference)
  have hp : FP e BitEncoding.unaryNat Prod.fst := PairProjectionMachines.fp_fst _ _
  have hv : FP (circuitCodec Reference) rawInstanceCodec instanceRaw := fp_code_view _ _ _ (fun _ => rfl)
  have hr := (PairProjectionMachines.fp_snd BitEncoding.unaryNat (circuitCodec Reference)).comp hv
  have ht := hr.comp (PairProjectionMachines.fp_snd _ _)
  have hg := ht.comp (PairProjectionMachines.fp_fst _ _)
  have hx := (ht.comp (PairProjectionMachines.fp_snd _ _)).comp (PairProjectionMachines.fp_fst _ _)
  have hw := hx.comp (ListUnaryLengthMachine.fp_length BitEncoding.bool)
  have hn := hg.comp (ListUnaryLengthMachine.fp_length rawGateCodec)
  have h4w := ((fp_const e BitEncoding.unaryNat 4).pair hw).comp UnaryPolynomialMachines.fp_mul
  have hq := (h4w.pair (fp_const e BitEncoding.unaryNat 41)).comp UnaryPolynomialMachines.fp_add
  have hprod := (hq.pair hn).comp UnaryPolynomialMachines.fp_mul
  have hbudget := (hprod.pair hp).comp UnaryPolynomialMachines.fp_add
  have h := ((h4w.pair hbudget).comp UnaryPolynomialMachines.fp_add).pair (fp_const e BitEncoding.unaryNat 40)
  apply (h.comp UnaryPolynomialMachines.fp_add).congr
  intro q
  simp only [Function.comp_def,depth,precision,instanceRaw,List.length_ofFn,List.length_map]

def scheduledQuery {G : Library} (C : Compilers G) (q : ℕ×Instance Reference) : Instance G :=
  (ResourceSimulationBlocks.dyadicGateFamily C).query (depth q.1 q.2,q.2)

/-- The complete resource-to-original-gate compiler, including its variable
accuracy, arbitrary source placements, private ancillas, and final endpoints. -/
theorem fp_scheduledQuery {G : Library} (C : Compilers G) :
    FP (BitEncoding.unaryNat.prod (circuitCodec Reference)) (circuitCodec G) (scheduledQuery C) :=
  (fp_depth.pair (PairProjectionMachines.fp_snd _ _)).comp
    (ResourceSimulationBlocks.dyadicGateFamily C).fp_query

/-- Actual output amplitude, with the product of the same emitted primitive
scalars, approximates every reference circuit amplitude to the requested error. -/
theorem query_error {G : Library} (C : Compilers G) (p : ℕ) (I : Instance Reference) :
    ‖(totalScalar C (depth p I) I.circuit)⁻¹ * (scheduledQuery C (p,I)).amplitude-
      I.amplitude‖ ≤ (1/2:ℝ)^p := by
  let d := depth p I
  have h := network_error C p I.circuit
  rw [Network.normalized,network_scalar,← matrixOperator_gadget,← matrixOperator_smul,
    ← matrixOperator_sub] at h
  have he := entry_norm_le
    ((totalScalar C d I.circuit)⁻¹ • (network C d I.circuit).compile.matrix-idealCircuit I.circuit)
    (doubleBits I.output) (doubleBits I.input)
  apply (le_trans ?_ (he.trans h))
  apply le_of_eq
  congr 1
  rw [scheduledQuery,GateFamily.query_amplitude]
  rw [network_matrix]
  have ht : idealCircuit I.circuit (doubleBits I.output) (doubleBits I.input)=I.amplitude :=
    idealCircuit_amplitude I.circuit I.input I.output
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,ht]
  rfl

theorem totalScalar_ne_zero {G : Library} (C : Compilers G) (d : ℕ) {w : ℕ}
    (L : Circuit Reference w) : totalScalar C d L ≠ 0 := by
  unfold totalScalar
  apply List.prod_ne_zero
  intro h
  obtain ⟨g,hg,he⟩ := List.mem_map.mp h
  exact blockScalar_ne_zero C d g.gate he

end AmplitudeNorm.ResourceSimulationGlobal
