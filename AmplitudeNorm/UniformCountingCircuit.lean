import AmplitudeNorm.ShiftedCountingSourceMachine

/-! A uniform compiler from the genuine unary-arity NOR instance encoding and a
binary signed shift to a complete physical reference-library circuit. -/
namespace AmplitudeNorm.UniformCountingCircuit
open Counting.CookLevin CountingReferenceGates CountingCircuitCode
open ShiftedCountingCircuit
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives

/-- Literal computational gate tags and wire lists for the fixed-block source. -/
def referenceCode (c : Counting.CookLevin.Instance) (threshold : ℕ) (phase : Bool) :
    Code (ReversibleBooleanCompiler.Instance.width (ShiftedCountingSource.shifted c threshold)) :=
  let d := ShiftedCountingSource.shifted c threshold
  let h := embed (inputPorts d) (hLayer d.arity)
  let center := classicalCode (ReversibleBooleanCompiler.Instance.cleanEvaluator d) ++
    phaseCode (inputPorts d (Fin.last c.arity)) phase
  h ++ center ++ h

theorem realize_referenceCode (c : Counting.CookLevin.Instance) (threshold : ℕ) (phase : Bool) :
    realize (referenceCode c threshold phase) =
      CountingSandwich.sandwich (Boundary.ports (ShiftedCountingSource.shifted c threshold))
        (middle (ShiftedCountingSource.shifted c threshold) (Fin.last c.arity) phase) := by
  simp only [referenceCode, realize_append, realize_embed, realize_hLayer,
    realize_classical, realize_phase]
  rfl

theorem reference_amplitude (c : Counting.CookLevin.Instance) (threshold : ℕ)
    (ht : threshold ≤ 2^c.arity) (phase : Bool) :
    (realize (referenceCode c threshold phase)).amplitude
      (Boundary.initial (ShiftedCountingSource.shifted c threshold))
      (Boundary.final (ShiftedCountingSource.shifted c threshold)) =
      (1/2 : ℂ)^(c.arity+1) *
        ((c.count : ℂ) + (if phase then -(threshold : ℂ) else threshold)) := by
  classical
  rw [realize_referenceCode, CountingSandwich.sandwich_amplitude _ _ _ _
    (Boundary.initial_ports _) (Boundary.final_ports _)
    (Boundary.output (ShiftedCountingSource.shifted c threshold))
    (fun z : Bits (c.arity+1) => if phase && z (Fin.last c.arity) then (-1 : ℂ) else 1)
    (middle_basis (ShiftedCountingSource.shifted c threshold) (Fin.last c.arity) phase)]
  simp_rw [Boundary.outside_iff]
  apply congrArg (fun v : ℂ => (1/2 : ℂ)^(c.arity+1) * v)
  change (∑ z : Bits (c.arity+1),
    if (ShiftedCountingSource.shifted c threshold).eval (List.ofFn z) then
      (if phase && z (Fin.last c.arity) then (-1 : ℂ) else 1) else 0) = _
  simp_rw [ShiftedCountingSource.eval_eq]
  exact ShiftedCountingCircuit.predicate_sum c threshold ht phase

def code (c : Counting.CookLevin.Instance) (k : ℤ) :
    Code (ReversibleBooleanCompiler.Instance.width (ShiftedCountingSource.shifted c k.natAbs)) :=
  referenceCode c k.natAbs (decide (0 < k))

def inputBits (c : Counting.CookLevin.Instance) (k : ℤ) :
    Bits (ReversibleBooleanCompiler.Instance.width (ShiftedCountingSource.shifted c k.natAbs)) :=
  fun _ => false

def outputBits (c : Counting.CookLevin.Instance) (k : ℤ) :
    Bits (ReversibleBooleanCompiler.Instance.width (ShiftedCountingSource.shifted c k.natAbs)) :=
  Function.update (inputBits c k)
    (ReversibleBooleanCompiler.Instance.flagWire (ShiftedCountingSource.shifted c k.natAbs)) true

noncomputable def oracleInstance (c : Counting.CookLevin.Instance) (k : ℤ) :
    RelationalOracle.Instance library :=
  ⟨ReversibleBooleanCompiler.Instance.width (ShiftedCountingSource.shifted c k.natAbs),
    realize (code c k), inputBits c k, outputBits c k⟩

/-- Every integer shift in the full interval, including both endpoints and zero. -/
theorem amplitude (c : Counting.CookLevin.Instance) (k : ℤ)
    (hl : -((2 : ℤ)^c.arity) ≤ k) (hu : k ≤ (2 : ℤ)^c.arity) :
    (oracleInstance c k).amplitude = ((c.count : ℂ) - (k : ℂ)) / (2 : ℂ)^(c.arity+1) := by
  have habs : k.natAbs ≤ 2^c.arity := by
    have he : (k.natAbs : ℤ) ≤ (2 : ℤ)^c.arity := by
      rw [Int.natCast_natAbs]
      exact abs_le.mpr ⟨hl,hu⟩
    exact_mod_cast he
  change (realize (referenceCode c k.natAbs (decide (0 < k)))).amplitude
    (Boundary.initial _) (Boundary.final _) = _
  rw [reference_amplitude c k.natAbs habs]
  have hs : (if decide (0 < k) then -(k.natAbs : ℂ) else k.natAbs) = -(k : ℂ) := by
    by_cases h : 0 < k
    · simp only [h, decide_true, ↓reduceIte]
      have he : (k.natAbs : ℂ) = (k : ℂ) := by
        have hh := congrArg (fun t : ℤ => (t : ℂ)) (Int.natAbs_of_nonneg (le_of_lt h))
        simpa only [Int.cast_natCast] using hh
      rw [he]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have he : (k.natAbs : ℤ) = -k := by
        rw [Int.natCast_natAbs, abs_of_nonpos (le_of_not_gt h)]
      have hh := congrArg (fun t : ℤ => (t : ℂ)) he
      simpa only [Int.cast_natCast, Int.cast_neg] using hh
  rw [hs, show (1/2 : ℂ) = (2 : ℂ)⁻¹ by norm_num, inv_pow]
  ring

theorem resources (c : Counting.CookLevin.Instance) (k : ℤ) :
    (code c k).length ≤ 22*c.gates.length+508*c.arity+314 ∧
      (oracleInstance c k).width ≤ 4*c.gates.length+93*c.arity+62 := by
  have hg := ShiftedCountingSource.instance_gate_bound c k.natAbs
  constructor
  · rw [← realize_length, code, realize_referenceCode, CountingSandwich.sandwich_length]
    simp only [middle, List.length_append, ReversibleBooleanCompiler.Instance.circuit_length,
      CountingPhaseGate.optionalPhase_length, ShiftedCountingSource.instance_arity]
    split_ifs <;> omega
  · change ReversibleBooleanCompiler.Instance.width _ ≤ _
    unfold ReversibleBooleanCompiler.Instance.width
    rw [ShiftedCountingSource.instance_arity]
    omega

open CountingCircuitWrapperMachine in
theorem describe_referenceCode (c : Counting.CookLevin.Instance) (threshold : ℕ) (phase : Bool) :
    describe (referenceCode c threshold phase) =
      hGates (c.arity+1) ++
        (CountingCompilerPrimitives.cleanEvaluator (ShiftedCountingSource.shifted c threshold) ++
          zGates c.arity phase) ++ hGates (c.arity+1) := by
  simp only [referenceCode, describe, List.map_append]
  change describe (embed _ (hLayer _)) ++
    (describe (classicalCode _) ++ describe (phaseCode _ _)) ++ describe (embed _ (hLayer _)) = _
  rw [describe_inputH, CountingCompilerPrimitives.cleanEvaluator_raw, describe_phase]
  rfl

def rawInstance (c : Counting.CookLevin.Instance) (k : ℤ) : RelationalOracle.RawInstance :=
  CountingCircuitWrapperMachine.rawReference (ShiftedCountingSource.shifted c k.natAbs) (decide (0 < k))

theorem outputBits_list (c : Counting.CookLevin.Instance) (k : ℤ) :
    List.ofFn (outputBits c k) =
      List.replicate (CountingCircuitWrapperMachine.width (ShiftedCountingSource.shifted c k.natAbs)-1)
        false ++ [true] := by
  let d := ShiftedCountingSource.shifted c k.natAbs
  let m := d.arity+4+4*d.gates.length
  change List.ofFn (Function.update (fun _ : Fin (m+1) => false) (Fin.last m) true) =
    List.replicate ((m+1)-1) false ++ [true]
  rw [List.ofFn_succ']
  simp

theorem rawInstance_eq (c : Counting.CookLevin.Instance) (k : ℤ) :
    rawInstance c k = RelationalOracle.instanceRaw (oracleInstance c k) := by
  unfold rawInstance CountingCircuitWrapperMachine.rawReference oracleInstance RelationalOracle.instanceRaw
  apply Prod.ext
  · rfl
  apply Prod.ext
  · simp only [realize, List.map_map]
    change _ = describe (code c k)
    rw [code, describe_referenceCode]
    rfl
  apply Prod.ext
  · change List.replicate (ReversibleBooleanCompiler.Instance.width
        (ShiftedCountingSource.shifted c k.natAbs)) false =
        List.ofFn (fun _ : Fin (ReversibleBooleanCompiler.Instance.width
          (ShiftedCountingSource.shifted c k.natAbs)) => false)
    simp
  · exact (outputBits_list c k).symm

/-- Explicit serialized circuit, including every boundary bit and ordered port. -/
def encode (c : Counting.CookLevin.Instance) (k : ℤ) : List Bool :=
  RelationalOracle.rawInstanceCodec.encode (rawInstance c k)

theorem decode_encode (c : Counting.CookLevin.Instance) (k : ℤ) :
    (RelationalOracle.circuitCodec library).decode (encode c k) = some (oracleInstance c k) := by
  rw [encode, rawInstance_eq]
  exact (RelationalOracle.circuitCodec library).decode_encode _

abbrev sourceEncoding := Counting.CookLevin.Instance.encoding.prod BitEncoding.int

theorem fp_positive : FP BitEncoding.int BitEncoding.bool (fun k => decide (0 < k)) := by
  have hparts := fp_int_parts
  have hsign := hparts.comp (fp_fst _ _)
  have hzero := RationalCircuits.fp_integer_isZero
  exact ((hsign.pair hzero).comp (fp_bool_gate (fun p => !p.1 && !p.2))).congr (fun k => by
    cases k <;> simp [intParts, Int.natCast_pos, Nat.pos_iff_ne_zero])

/-- This theorem contains the complete genuine TM2 compiler, not just a bound
on the length of its desired output. -/
theorem fp_rawInstance : FP sourceEncoding RelationalOracle.rawInstanceCodec
    (fun p => rawInstance p.1 p.2) := by
  have hc := fp_fst Counting.CookLevin.Instance.encoding BitEncoding.int
  have hk := fp_snd Counting.CookLevin.Instance.encoding BitEncoding.int
  have habs := hk.comp fp_int_natAbs
  have hs := (hc.pair habs).comp ShiftedCountingSourceMachine.fp_shifted
  have hphase := hk.comp fp_positive
  exact (hs.pair hphase).comp CountingCircuitWrapperMachine.fp_rawReference

/-- The machine's output words are exactly the faithful physical circuit codec. -/
theorem fp_oracleInstance : FP sourceEncoding (RelationalOracle.circuitCodec library)
    (fun p => oracleInstance p.1 p.2) :=
  fp_rawInstance.transportOutput (fun p => congrArg RelationalOracle.rawInstanceCodec.encode
    (rawInstance_eq p.1 p.2))

theorem fp_encode : FP sourceEncoding BitEncoding.bits (fun p => encode p.1 p.2) :=
  fp_rawInstance.comp (fp_code_view RelationalOracle.rawInstanceCodec BitEncoding.bits
    RelationalOracle.rawInstanceCodec.encode (fun _ => rfl))

end AmplitudeNorm.UniformCountingCircuit
