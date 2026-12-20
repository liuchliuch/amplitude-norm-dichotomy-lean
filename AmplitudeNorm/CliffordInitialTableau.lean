import AmplitudeNorm.CliffordTableauRun

/-! Polynomial-time construction and evolution of all n signed Z stabilizers
of the original computational input. Every output row has literal matrix
semantics for the common-frame circuit. This does not reconstruct global phase. -/
noncomputable section
namespace AmplitudeNorm.CliffordInitialTableau
open CliffordTableau CliffordTableauRun PauliCentralizer PauliAlgebra CliffordStabilizers
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives RelationalOracle
open MonomialMachineLists

abbrev Context := List Bool × (Bool × ℕ)
def contextEncoding : BitEncoding Context := BitEncoding.bool.list.prod (BitEncoding.bool.prod BitEncoding.nat)

def initialRow (p : Context) : RawLabel :=
  let zs := p.1.map (fun _ => false)
  (zs,write zs p.2.2 true,if p.2.1 then 2 else 0)

def initial (xs : List Bool) : List RawLabel := xs.zipIdx.map (fun p => initialRow (xs,p))

theorem fp_initialRow : FP contextEncoding rawLabelEncoding initialRow := by
  have hx := fp_fst BitEncoding.bool.list (BitEncoding.bool.prod BitEncoding.nat)
  have hp := fp_snd BitEncoding.bool.list (BitEncoding.bool.prod BitEncoding.nat)
  have hb := hp.comp (fp_fst BitEncoding.bool BitEncoding.nat)
  have hi := hp.comp (fp_snd BitEncoding.bool BitEncoding.nat)
  have hz := hx.comp (ListMapMachines.fp_map BitEncoding.bool BitEncoding.bool (fun _ => false)
    (fp_const BitEncoding.bool BitEncoding.bool false))
  have hw := (hz.pair (hi.pair (fp_const contextEncoding BitEncoding.bool true))).comp fp_write
  have hk := hb.comp (fp_bool_unary BitEncoding.nat (fun b => if b then 2 else 0))
  exact hz.pair (hw.pair hk)

theorem fp_initial : FP BitEncoding.bool.list rawLabelEncoding.list initial := by
  have hz := ListIndexMachines.fp_zipIdx BitEncoding.bool
  exact ((fp_id BitEncoding.bool.list).pair hz).comp
    (ListContextMachines.fp_mapWithContext BitEncoding.bool.list (BitEncoding.bool.prod BitEncoding.nat)
      rawLabelEncoding initialRow fp_initialRow)

def basisLabel {n : ℕ} (x : Bits n) (i : Fin n) : Label n :=
  (fun _ => false, fun j => decide (j = i), if x i then ⟨2,by decide⟩ else 0)

theorem basisLabel_matrix {n : ℕ} (x : Bits n) (i : Fin n) :
    matrix (basisLabel x i) = sign (fun j => decide (j = i)) x • Z (fun j => decide (j = i)) := by
  rw [matrix, pauli_eq_XZ]
  simp only [basisLabel, X_zero, Matrix.one_mul, sign_single]
  cases h : x i <;> simp [h, Complex.I_sq]

theorem initialRow_physical {n : ℕ} (x : Bits n) (i : Fin n) :
    initialRow (List.ofFn x,(x i,i.val)) = encodeLabel (basisLabel x i) := by
  simp only [initialRow, List.map_ofFn, Function.comp_def, write_ofFn, encodeLabel, basisLabel]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply congrArg List.ofFn
      funext j
      by_cases h : j = i <;> simp [h]
    · cases h : x i <;> simp [h]

theorem initial_physical {n : ℕ} (x : Bits n) :
    initial (List.ofFn x) = (List.ofFn (basisLabel x)).map encodeLabel := by
  have hz : (List.ofFn x).zipIdx = List.ofFn (fun i : Fin n => (x i,i.val)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  simp only [initial,hz,List.map_ofFn]
  congr 1
  funext i
  exact initialRow_physical x i

variable (G : Library) (D : DiagonalUnaryFrame)
variable (hD : ∀ g, IsClifford (D.conjugate (G.matrix g)))

def evaluateRaw (r : RawInstance) : List RawLabel :=
  evolve G D hD (r.2.1,initial r.2.2.1)

theorem fp_evaluateRaw : FP rawInstanceCodec rawLabelEncoding.list (evaluateRaw G D hD) := by
  have hr := fp_snd BitEncoding.nat (rawGateCodec.list.prod (BitEncoding.bool.list.prod BitEncoding.bool.list))
  have hg := hr.comp (fp_fst rawGateCodec.list (BitEncoding.bool.list.prod BitEncoding.bool.list))
  have hx := (hr.comp (fp_snd rawGateCodec.list (BitEncoding.bool.list.prod BitEncoding.bool.list))).comp
    (fp_fst BitEncoding.bool.list BitEncoding.bool.list)
  exact (hg.pair (hx.comp fp_initial)).comp (fp_evolve G D hD)

def outputLabel {n : ℕ} (C : Circuit G n) (x : Bits n) (i : Fin n) : Label n :=
  physicalRun G D hD C (basisLabel x i)

theorem outputLabel_matrix {n : ℕ} (C : Circuit G n) (x : Bits n) (i : Fin n) :
    matrix (outputLabel G D hD C x i) =
      sign (fun j => decide (j = i)) x •
        (C.frameEval D * Z (fun j => decide (j = i)) * (C.frameEval D).conjTranspose) := by
  rw [outputLabel, physicalRun_correct, basisLabel_matrix, Matrix.mul_smul, Matrix.smul_mul]

theorem outputLabel_stabilizes {n : ℕ} (C : Circuit G n) (x : Bits n) (i : Fin n) :
    (matrix (outputLabel G D hD C x i)).mulVec (fun y => C.frameEval D y x) =
      (fun y => C.frameEval D y x) := by
  rw [outputLabel_matrix]
  have hu : (C.frameEval D).conjTranspose * C.frameEval D = 1 := by
    rw [Circuit.frameEval_eq]
    exact CliffordFrameAlgebraic.conjugate_left_unitary D _ (CircuitUnitarity.circuit_left_unitary C)
  exact (column_stabilizers (C.frameEval D) hu
    (CliffordPlacement.frameEval_isClifford G D hD C) x (fun j => decide (j = i))).2

theorem evaluateRaw_instance (i : Instance G) :
    evaluateRaw G D hD (instanceRaw i) =
      (List.ofFn (outputLabel G D hD i.circuit i.input)).map encodeLabel := by
  rw [evaluateRaw,instanceRaw,initial_physical,evolve_physical]
  simp only [List.map_ofFn]
  rfl

/-- Unconditional polynomial bit-time signed-stabilizer tableau construction
for any original library equipped with its literal common diagonal frame. -/
theorem fp_tableau : FP (circuitCodec G) rawLabelEncoding.list
    (fun i : Instance G => (List.ofFn (outputLabel G D hD i.circuit i.input)).map encodeLabel) := by
  have hv : FP (circuitCodec G) rawInstanceCodec (instanceRaw (G := G)) :=
    fp_code_view _ _ _ (fun _ => rfl)
  exact (hv.comp (fp_evaluateRaw G D hD)).congr (evaluateRaw_instance G D hD)

end AmplitudeNorm.CliffordInitialTableau
