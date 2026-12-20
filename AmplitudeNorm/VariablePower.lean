import AmplitudeNorm.CircuitTensorMachine
import AmplitudeNorm.OracleTotalityRecoveryCircuitSize
import PlanarHom.GraphParallelCode
import PlanarHom.RestrictedIterationMachine

/-! # Tensor powers with a unary copy count

A fixed machine retains the source instance and appends a disjoint copy at
each iteration. The endpoint strings explicitly encode every wire. Their
length bounds the width, giving a polynomial bound on the size of each
intermediate encoding in terms of the source encoding and unary count. -/
namespace AmplitudeNorm.Amplification
open PlanarHom Complexity PairProjectionMachines
open RelationalOracle CircuitTensorMachine

theorem power_length {G : Library} (i : Instance G) (t : ℕ) :
    (power i t).circuit.length = i.circuit.length * t :=
  (CircuitTensor.power_length i.circuit t).trans (Nat.mul_comm t _)

private theorem sum_size_le {α : Type} (l : List α) (f : α → ℕ) (n : ℕ)
    (h : ∀ a ∈ l, f a ≤ n) : (l.map f).sum ≤ l.length * n := by
  have hs := (l.map f).sum_le_length_nsmul n (by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact h a ha)
  simpa only [List.length_map, smul_eq_mul] using hs

private theorem bits_size (l : List Bool) :
    (BitEncoding.bool.list.encode l).length ≤ 5 * l.length + 1 := by
  rw [list_code_length]
  have h := sum_size_le l (fun b => (BitEncoding.bool.encode b).length) 1
    (fun _ _ => le_rfl)
  have := encodeNat_length_le l.length
  omega

/-- The fixed sum of gate arities bounds each arity, also for empty libraries. -/
private def arityBound (G : Library) : ℕ := ∑ g, G.arity g

private def gateBound (G : Library) (n : ℕ) : ℕ :=
  2 * G.gateCount + 3 * arityBound G + 2 + 2 * (arityBound G * n)

private theorem gate_size {G : Library} {w : ℕ} (g : PlacedGate G w)
    {n : ℕ} (hw : w ≤ n) : rawGateSize (gateRaw g) ≤ gateBound G n := by
  have ha : G.arity g.gate ≤ arityBound G :=
    Finset.single_le_sum (f := G.arity) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hi := (encodeNat_length_le g.gate.val).trans g.gate.isLt.le
  have hc := (encodeNat_length_le (G.arity g.gate)).trans ha
  have hs := sum_size_le (gateRaw g).2 (fun k => (BitEncoding.nat.encode k).length) n (by
    intro k hk
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hk
    exact (encodeNat_length_le _).trans ((g.wires j).isLt.le.trans hw))
  simp only [gateRaw, List.length_ofFn] at hs
  have h := hs.trans (Nat.mul_le_mul_right n ha)
  simp only [rawGateSize, gateBound, gateRaw, List.length_ofFn]
  omega

-- Count the width header, framed gate list, and two framed endpoint strings.
private theorem circuit_size {G : Library} (i : Instance G) {n : ℕ}
    (hw : i.width ≤ n) (hm : i.circuit.length ≤ n) :
    ((circuitCodec G).encode i).length ≤ 23 * n + 4 * (n * gateBound G n) + 8 := by
  rw [circuit_code_length]
  have hg := (sum_size_le i.circuit (fun g => rawGateSize (gateRaw g)) (gateBound G n)
    (fun g _ => gate_size g hw)).trans (Nat.mul_le_mul_right _ hm)
  have hn := (encodeNat_length_le i.width).trans hw
  have hc := (encodeNat_length_le i.circuit.length).trans hm
  have hx := bits_size (List.ofFn i.input)
  have hy := bits_size (List.ofFn i.output)
  simp only [List.length_ofFn] at hx hy
  omega

private def stateCodec (G : Library) : BitEncoding (Instance G × Instance G) :=
  (circuitCodec G).prod (circuitCodec G)

private def step {G : Library} (p : Instance G × Instance G) : Instance G × Instance G :=
  (p.1, parallel p.2 p.1)

private theorem fp_step (G : Library) : FP (stateCodec G) (stateCodec G) step := by
  have h := fp_code_view (circuitCodec G) rawInstanceCodec instanceRaw (fun _ => rfl)
  have a := fp_fst (circuitCodec G) (circuitCodec G)
  have b := fp_snd (circuitCodec G) (circuitCodec G)
  have append := ((b.comp h).pair (a.comp h)).comp fp_parallelRaw
  have hp : FP (stateCodec G) (circuitCodec G) (fun p => parallel p.2 p.1) :=
    append.transportOutput (fun p => congrArg rawInstanceCodec.encode (parallel_raw p.2 p.1).symm)
  exact a.pair hp

private theorem iterate_step {G : Library} (i : Instance G) (t : ℕ) :
    step^[t] (i, power i 0) = (i, power i t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- The loop consumes a unary counter followed by the original instance
and an empty accumulator, all serialized by the preparation machine. -/
private def prepared (G : Library) : BitEncoding (Instance G × ℕ) :=
  (BitEncoding.unaryNat.prod (stateCodec G)).retract
    (fun p => (p.2, p.1, power p.1 0)) (fun v => (v.2.1, v.1)) (fun _ => rfl)

private theorem fp_prepare (G : Library) :
    FP ((circuitCodec G).prod BitEncoding.unaryNat) (prepared G) id := by
  have a := fp_fst (circuitCodec G) BitEncoding.unaryNat
  have t := fp_snd (circuitCodec G) BitEncoding.unaryNat
  exact (t.pair (a.pair (a.comp (fp_power G 0)))).transportOutput (fun _ => rfl)

-- For prepared input length N, both the width and the number of gates in
-- every partial tensor power are at most N². Substitution into circuit_size
-- gives a quartic bound after including the retained source instance.
open Polynomial in
private noncomputable def sizeBound (G : Library) : Polynomial ℕ :=
  let n := X * X
  let gate := C (2 * G.gateCount + 3 * arityBound G + 2) + C 2 * (C (arityBound G) * n)
  C 2 * X + C 23 * n + C 4 * (n * gate) + C 9

private theorem state_size {G : Library} (p : Instance G × ℕ) (k : ℕ) (hk : k ≤ p.2) :
    ((stateCodec G).encode (step^[k] (p.1, power p.1 0))).length ≤
      (sizeBound G).eval ((prepared G).encode p).length := by
  let N := ((prepared G).encode p).length
  have hs : ((circuitCodec G).encode p.1).length ≤ N ∧ p.2 ≤ N := by
    simp only [N, prepared, stateCodec, BitEncoding.retract, BitEncoding.prod_length,
      BitEncoding.unaryNat_length]
    omega
  have h := OracleTotalityRecovery.decoded_instance_size_bounds G _ p.1
    ((circuitCodec G).decode_encode p.1)
  have hw : (power p.1 k).width ≤ N * N := by
    change CircuitTensor.powerWidth p.1.width k ≤ N * N
    rw [CircuitTensor.powerWidth_eq]
    exact Nat.mul_le_mul (hk.trans hs.2) (h.1.trans hs.1)
  have hm : (power p.1 k).circuit.length ≤ N * N := by
    rw [power_length]
    exact Nat.mul_le_mul (h.2.trans hs.1) (hk.trans hs.2)
  have hb := circuit_size (power p.1 k) hw hm
  rw [iterate_step]
  simp only [stateCodec, BitEncoding.prod_length, sizeBound, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  simp only [gateBound, N] at hb
  omega

/-- A single polynomial-time machine constructs the tensor power for every
unary copy count, including zero. Its output is an ordinary physical instance. -/
theorem fp_variablePower (G : Library) :
    FP ((circuitCodec G).prod BitEncoding.unaryNat) (circuitCodec G)
      (fun p => power p.1 p.2) := by
  obtain ⟨body⟩ := fp_step G
  have loop : FP (prepared G) (stateCodec G)
      (fun p => step^[p.2] (p.1, power p.1 0)) :=
    ⟨BoundedIterationMachine.computerOn (prepared G) (stateCodec G) step Prod.snd
      (fun p => (p.1, power p.1 0)) (fun _ => rfl) body (sizeBound G) state_size⟩
  exact (((fp_prepare G).comp loop).comp (fp_snd _ _)).congr
    (fun p => by simp only [Function.comp_apply, id_eq, iterate_step])

end AmplitudeNorm.Amplification
