import AmplitudeNorm.ResourceNetworkCompose

/-! Genuine variable-length, variable-arity whole-chain assembly. Its input is
an explicit list of serialized actual gadgets with matching ordered boundaries.
Every intermediate circuit-code size is bounded from the literal input code,
not from an assumed abstract compiler running time. -/
noncomputable section
namespace AmplitudeNorm.ResourceNetworkMachine
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives MachineComposition
open RelationalOracle PhysicalCompilerWord

/-- Typed physical chain; no target matrices or approximation claims occur in
this syntax, and only original-library gadgets may appear. -/
inductive Plan (G : Library) : ℕ → ℕ → Type where
  | nil (n : ℕ) : Plan G n n
  | cons {m n p : ℕ} (gadget : Gadget G m n) (rest : Plan G n p) : Plan G m p

def Plan.codes {G : Library} {m n : ℕ} : Plan G m n → List Raw
  | .nil _ => []
  | .cons T P => raw T :: P.codes

def Plan.totalWidth {G : Library} {m n : ℕ} : Plan G m n → ℕ
  | .nil _ => 0
  | .cons T P => T.width+P.totalWidth

def Plan.totalGates {G : Library} {m n : ℕ} : Plan G m n → ℕ
  | .nil _ => 0
  | .cons T P => T.circuit.length+P.totalGates

def Plan.compileFrom {G : Library} {m n : ℕ} : Plan G m n → {a : ℕ} → Gadget G a m → Gadget G a n
  | .nil _, _, S => S
  | .cons T P, _, S => P.compileFrom (GadgetComposition.compose S T)

def Plan.matrix {G : Library} {m n : ℕ} : Plan G m n → Matrix (Bits n) (Bits m) ℂ
  | .nil _ => 1
  | .cons T P => P.matrix*T.matrix

theorem Plan.compileFrom_matrix {G : Library} {m n a : ℕ}
    (P : Plan G m n) (S : Gadget G a m) : (P.compileFrom S).matrix = P.matrix*S.matrix := by
  induction P with
  | nil n => simp [compileFrom,Plan.matrix]
  | cons T P ih =>
    rw [compileFrom, ih, GadgetComposition.compose_matrix]
    exact (Matrix.mul_assoc _ _ _).symm

theorem Plan.compileFrom_raw {G : Library} {m n a : ℕ}
    (P : Plan G m n) (S : Gadget G a m) :
    P.codes.foldl composeRaw (raw S) = raw (P.compileFrom S) := by
  induction P with
  | nil n => rfl
  | cons T P ih =>
    simp only [codes,List.foldl_cons,composeRaw_raw,compileFrom,ih]

/-- Every prefix is again an actual original-library gadget. The fresh blocks
and gate lists grow additively, despite arbitrary intermediate arities. -/
theorem Plan.prefix_realization {G : Library} {m n a : ℕ}
    (P : Plan G m n) (S : Gadget G a m) (i : ℕ) :
    ∃ b : ℕ, ∃ T : Gadget G a b,
      (P.codes.take i).foldl composeRaw (raw S) = raw T ∧
      T.width ≤ S.width+P.totalWidth ∧
      T.circuit.length ≤ S.circuit.length+P.totalGates := by
  induction P generalizing a i with
  | nil n => exact ⟨n,S,by simp [codes],by simp [totalWidth],by simp [totalGates]⟩
  | cons U P ih =>
    cases i with
    | zero => exact ⟨_,S,rfl,by simp [totalWidth],by simp [totalGates]⟩
    | succ i =>
      obtain ⟨b,T,he,hw,hg⟩ := ih (GadgetComposition.compose S U) i
      refine ⟨b,T,?_,?_,?_⟩
      · simpa only [codes,List.take_succ_cons,List.foldl_cons,composeRaw_raw] using he
      · simpa only [GadgetComposition.compose_width,totalWidth,Nat.add_assoc] using hw
      · simpa only [GadgetComposition.compose_length,totalGates,Nat.add_assoc] using hg

theorem raw_width_le_code {G : Library} {m n : ℕ} (T : Gadget G m n) :
    T.width ≤ (codec.encode (raw T)).length := by
  have h := BitEncoding.list_length_le BitEncoding.bool (List.ofFn T.initialBits)
  simp only [List.length_ofFn] at h
  simp only [codec,raw,rawInstanceCodec,BitEncoding.prod_length]
  omega

theorem raw_gates_le_code {G : Library} {m n : ℕ} (T : Gadget G m n) :
    T.circuit.length ≤ (codec.encode (raw T)).length := by
  have h := BitEncoding.list_length_le rawGateCodec (T.circuit.map gateRaw)
  simp only [List.length_map] at h
  simp only [codec,raw,rawInstanceCodec,BitEncoding.prod_length]
  omega

theorem Plan.width_le_code_sum {G : Library} {m n : ℕ} (P : Plan G m n) :
    P.totalWidth ≤ (P.codes.map (fun r => (codec.encode r).length)).sum := by
  induction P with
  | nil n => simp [totalWidth,codes]
  | cons T P ih =>
    simpa only [totalWidth,codes,List.map_cons,List.sum_cons] using Nat.add_le_add (raw_width_le_code T) ih

theorem Plan.gates_le_code_sum {G : Library} {m n : ℕ} (P : Plan G m n) :
    P.totalGates ≤ (P.codes.map (fun r => (codec.encode r).length)).sum := by
  induction P with
  | nil n => simp [totalGates,codes]
  | cons T P ih =>
    simpa only [totalGates,codes,List.map_cons,List.sum_cons] using Nat.add_le_add (raw_gates_le_code T) ih

/-- Uniform bound when the boundary arities themselves vary with the input. -/
def assemblySize (G : Library) : Polynomial ℕ :=
  sizePolynomial G 0 0 Polynomial.X Polynomial.X +
    Polynomial.C 3*(Polynomial.C 3+Polynomial.C 2*Polynomial.X)*Polynomial.X

theorem raw_size_uniform {G : Library} {m n : ℕ} (T : Gadget G m n) (N : ℕ)
    (hw : T.width ≤ N) (hg : T.circuit.length ≤ N) :
    (codec.encode (raw T)).length ≤ (assemblySize G).eval N := by
  have hm : m ≤ N := (show m ≤ T.width by
    simpa using Fintype.card_le_of_injective T.inputPorts T.inputPorts.injective).trans hw
  have hn : n ≤ N := (show n ≤ T.width by
    simpa using Fintype.card_le_of_injective T.outputPorts T.outputPorts.injective).trans hw
  have h := raw_size T Polynomial.X Polynomial.X N (by simpa using hw) (by simpa using hg)
  have he : (sizePolynomial G m n Polynomial.X Polynomial.X).eval N =
      (sizePolynomial G 0 0 Polynomial.X Polynomial.X).eval N+(3+2*N)*(2*m+n) := by
    simp only [sizePolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_one]
    ring
  have hp := Nat.mul_le_mul_left (3+2*N) (show 2*m+n ≤ 3*N by omega)
  rw [he] at h
  simp only [assemblySize,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  nlinarith

/-- A promise of physical well-formedness changes no input bits. The finite
machine below reads the literal raw list, not a choice of semantic witness. -/
def ClosedCodes (G : Library) := {rs : List Raw // ∃ P : Plan G 0 0, P.codes=rs}
def closedCodec (G : Library) : BitEncoding (ClosedCodes G) :=
  codec.list.restrict (fun rs => ∃ P : Plan G 0 0, P.codes=rs)

def AssemblyInput (G : Library) :=
  {q : Raw×List Raw // q.1=raw (identity G 0) ∧ ∃P : Plan G 0 0, P.codes=q.2}
def assemblyInputCodec (G : Library) : BitEncoding (AssemblyInput G) :=
  (codec.prod codec.list).restrict (fun q => q.1=raw (identity G 0) ∧ ∃P : Plan G 0 0, P.codes=q.2)

theorem assembly_prefix_size (G : Library) (q : AssemblyInput G) (i : ℕ) :
    (codec.encode ((q.val.2.take i).foldl composeRaw q.val.1)).length ≤
      (assemblySize G).eval ((assemblyInputCodec G).encode q).length := by
  obtain ⟨P,hP⟩ := q.property.2
  let N := ((assemblyInputCodec G).encode q).length
  have hs : (P.codes.map (fun r => (codec.encode r).length)).sum ≤ N := by
    have hh := list_code_length codec P.codes
    change _ ≤ ((codec.prod codec.list).encode q.val).length
    rw [BitEncoding.prod_length, ← hP]
    omega
  obtain ⟨b,T,he,hw,hg⟩ := P.prefix_realization (identity G 0) i
  rw [q.property.1, ← hP, he]
  apply raw_size_uniform T N
  · have ht := P.width_le_code_sum.trans hs
    change T.width ≤ 0+P.totalWidth at hw
    omega
  · have ht := P.gates_le_code_sum.trans hs
    change T.circuit.length ≤ 0+P.totalGates at hg
    omega

theorem fp_assembly_run (G : Library) : FP (assemblyInputCodec G) codec
    (fun q => q.val.2.foldl composeRaw q.val.1) :=
  ⟨ListFoldMachines.computerOn (assemblyInputCodec G) codec codec composeRaw
    (fun q => q.val.1) (fun q => q.val.2) (fun _ => rfl)
    (Classical.choice fp_composeRaw) (assemblySize G) (fun q i _ => assembly_prefix_size G q i)⟩

def assemble (G : Library) (rs : ClosedCodes G) : Raw :=
  rs.val.foldl composeRaw (raw (identity G 0))

/-- Complete variable-list assembly, with a genuine polynomial bound in the
serialized input size. Every routing lookup, address and endpoint is charged. -/
theorem fp_assemble (G : Library) : FP (closedCodec G) codec (assemble G) := by
  have hv : FP (closedCodec G) codec.list Subtype.val := fp_code_view _ _ _ (fun _ => rfl)
  let prepare : ClosedCodes G → AssemblyInput G := fun rs =>
    ⟨(raw (identity G 0),rs.val),rfl,rs.property⟩
  have hp : FP (closedCodec G) (assemblyInputCodec G) prepare :=
    ((fp_const _ codec (raw (identity G 0))).pair hv).transportOutput (fun _ => rfl)
  exact hp.comp (fp_assembly_run G)

def ClosedCodes.plan {G : Library} (rs : ClosedCodes G) : Plan G 0 0 := Classical.choose rs.property

def assembledInstance (G : Library) (rs : ClosedCodes G) : Instance G :=
  let T := rs.plan.compileFrom (identity G 0)
  ⟨T.width,T.circuit,T.initialBits,T.finalBits⟩

theorem assemble_raw (G : Library) (rs : ClosedCodes G) :
    (assemble G rs).1 = instanceRaw (assembledInstance G rs) := by
  have hp : rs.plan.codes=rs.val := Classical.choose_spec rs.property
  unfold assemble
  rw [← hp, Plan.compileFrom_raw]
  rfl

/-- Physical oracle-query output, in the existing original-library codec. No
abstract `SimulatesCounting` runtime predicate appears in this theorem. -/
theorem fp_assembledInstance (G : Library) :
    FP (closedCodec G) (circuitCodec G) (assembledInstance G) :=
  ((fp_assemble G).comp (fp_fst rawInstanceCodec (BitEncoding.nat.list.prod BitEncoding.nat.list))).transportOutput
    (fun rs => congrArg rawInstanceCodec.encode (assemble_raw G rs))

end AmplitudeNorm.ResourceNetworkMachine
