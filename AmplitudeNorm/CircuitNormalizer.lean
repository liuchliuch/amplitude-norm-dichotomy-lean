import AmplitudeNorm.CircuitCodec
import AmplitudeNorm.OracleCanonical
import PlanarHom.GraphCodeNormalization
import PlanarHom.ListUnaryLengthMachine
import PlanarHom.UnaryPolynomialMachines

/-!
# Canonical circuit data from any valid query word

The outer circuit decoder validates the tuple of raw data. Structural
normalizers canonicalize the binary fields and list headers. The accepted
tuple is recovered exactly by reserializing the parsed circuit. All machine
costs are measured against the literal input word, including its padding.
-/
namespace AmplitudeNorm.Amplification
open PlanarHom Complexity BitEncoding PairProjectionMachines RelationalOracle

/-- The exponent is a fixed parameter of the compiler. -/
def copies (d m : ℕ) : ℕ := (m + 1) ^ d

theorem fp_copies (d : ℕ) : FP BitEncoding.unaryNat BitEncoding.unaryNat (copies d) := by
  exact (UnaryPolynomialMachines.fp_eval ((Polynomial.X + 1) ^ d)).congr
    (fun m => by simp [copies])

noncomputable def rawInstanceNormalizer : Normalizer rawInstanceCodec :=
  prodNormalizer natNormalizer
    (prodNormalizer (listNormalizer (prodNormalizer natNormalizer (listNormalizer natNormalizer)))
      (prodNormalizer (listNormalizer OracleCanonical.boolNormalizer)
        (listNormalizer OracleCanonical.boolNormalizer)))

private theorem list_ofFn_lookup {α : Type} {n : ℕ} (xs : List α) (h : xs.length = n) :
    (List.ofFn fun j : Fin n => xs[j.val]'(by omega)) = xs := by
  subst n
  exact List.ofFn_getElem

theorem gateRaw_of_parse {G : Library} {n : ℕ} {r : RawGate} {g : PlacedGate G n}
    (h : gateParse G n r = some g) : gateRaw g = r := by
  simp only [gateParse] at h
  split_ifs at h
  cases h
  exact Prod.ext rfl (list_ofFn_lookup _ (by assumption))

theorem gatesRaw_of_parse {G : Library} {n : ℕ} {rs : List RawGate} {gs : Circuit G n}
    (h : rs.mapM (gateParse G n) = some gs) : gs.map gateRaw = rs := by
  induction rs generalizing gs with
  | nil =>
    simp at h
    subst gs
    rfl
  | cons r rs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨g, hg, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, ht, hcons⟩ := Option.bind_eq_some_iff.mp hrest
    cases hcons
    rw [List.map_cons, gateRaw_of_parse hg, ih ht]

/-- Validation can reject a tuple, but it leaves every accepted field unchanged. -/
theorem instanceRaw_of_parse {G : Library} {r : RawInstance} {i : Instance G}
    (h : instanceParse G r = some i) : instanceRaw i = r := by
  unfold instanceParse at h
  obtain ⟨gs, hg, hi⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at hi
  cases hi
  exact Prod.ext rfl (Prod.ext (gatesRaw_of_parse hg)
    (Prod.ext (list_ofFn_lookup _ (by assumption)) (list_ofFn_lookup _ (by assumption))))

theorem raw_decode_of_word {G : Library} (w : ValidWord (circuitCodec G)) :
    rawInstanceCodec.decode w.raw = some (instanceRaw w.value) := by
  obtain ⟨r, hr, hi⟩ := Option.bind_eq_some_iff.mp w.decode_raw
  rw [instanceRaw_of_parse hi]
  exact hr

/-- Reuse the tuple normalizer on any word accepted by the circuit codec.
The input and output transports preserve the literal bit strings. -/
theorem fp_normalizeCircuit (G : Library) :
    FP (ValidWord.encoding (circuitCodec G)) (circuitCodec G) ValidWord.value := by
  let view : ValidWord (circuitCodec G) → ValidWord rawInstanceCodec :=
    fun w => ⟨w.raw, ⟨instanceRaw w.value, raw_decode_of_word w⟩⟩
  have fpRaw : FP (ValidWord.encoding rawInstanceCodec) rawInstanceCodec ValidWord.value :=
    ⟨rawInstanceNormalizer⟩
  have fpView : FP (ValidWord.encoding (circuitCodec G)) rawInstanceCodec
      (fun w => (view w).value) :=
    FP.transportInput view (by intro w; rfl) fpRaw
  exact fpView.transportOutput (fun w => congrArg rawInstanceCodec.encode
    (show (view w).value = instanceRaw w.value from ValidWord.value_eq (raw_decode_of_word w)))

/-- The gate list is explicit, so its length can be emitted in unary. -/
theorem fp_circuitLength (G : Library) :
    FP (circuitCodec G) BitEncoding.unaryNat (fun i => i.circuit.length) := by
  have raw : FP (circuitCodec G) rawInstanceCodec instanceRaw :=
    fp_code_view _ _ _ (fun _ => rfl)
  let endpoints := BitEncoding.bool.list.prod BitEncoding.bool.list
  have gates := (raw.comp (fp_snd BitEncoding.nat (rawGateCodec.list.prod endpoints))).comp
    (fp_fst rawGateCodec.list endpoints)
  apply (gates.comp (ListUnaryLengthMachine.fp_length rawGateCodec)).congr
  intro i
  change (i.circuit.map gateRaw).length = i.circuit.length
  exact List.length_map _

end AmplitudeNorm.Amplification
