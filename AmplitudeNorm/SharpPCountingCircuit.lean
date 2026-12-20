import AmplitudeNorm.UniformCountingCircuit
import AmplitudeNorm.CountingFoundation

/-! Query construction by composition of the Cook–Levin and reference circuit
compilers. The oracle machine handles adaptive count recovery separately. -/
namespace AmplitudeNorm.SharpPCountingCircuit
open PlanarHom.Complexity PlanarHom.SingleTapeNondeterministic
open CountingReferenceGates

abbrev queryInputEncoding := BitEncoding.bits.prod BitEncoding.int

noncomputable def query (M : PolynomialMachine) (p : List Bool × ℤ) :
    RelationalOracle.Instance library :=
  UniformCountingCircuit.oracleInstance (Counting.CookLevin.compile M p.1) p.2

/-- Composition preserves the original input words and the concrete physical
circuit encoding. Every step is executed by a real finite TM2. -/
theorem fp_query (M : PolynomialMachine) : FP queryInputEncoding
    (RelationalOracle.circuitCodec library) (query M) :=
  ((Counting.CookLevin.fp_compile M).prodMap (fp_id BitEncoding.int)).comp
    UniformCountingCircuit.fp_oracleInstance

noncomputable def queryComputer (M : PolynomialMachine) :
    Turing.TM2ComputableInPolyTime queryInputEncoding.encode
      (RelationalOracle.circuitCodec library).encode (query M) :=
  Classical.choice (fp_query M)

theorem query_amplitude (M : PolynomialMachine) (x : List Bool) (k : ℤ)
    (hl : -((2 : ℤ)^(M.time.eval x.length)) ≤ k)
    (hu : k ≤ (2 : ℤ)^(M.time.eval x.length)) :
    (query M (x,k)).amplitude = ((M.count x : ℂ) - (k : ℂ)) /
      (2 : ℂ)^(M.time.eval x.length+1) := by
  have h := UniformCountingCircuit.amplitude (Counting.CookLevin.compile M x) k hl hu
  rw [← Counting.CookLevin.compile_count] at h
  exact h

/-- The signed shifted-count circuit family for every standard-bit #P function,
with a genuine polynomial-time circuit-code generator and explicit denominator. -/
theorem sharpP_uniform_queries {f : AmplitudeNorm.Complexity.CountingFunction}
    (hf : AmplitudeNorm.Complexity.IsSharpP f) :
    ∃ p : Polynomial ℕ, ∃ q : List Bool × ℤ → RelationalOracle.Instance library,
      FP queryInputEncoding (RelationalOracle.circuitCodec library) q ∧
      ∀ (x : List Bool) (k : ℤ), -((2 : ℤ)^(p.eval x.length)) ≤ k →
        k ≤ (2 : ℤ)^(p.eval x.length) →
        (q (x,k)).amplitude = ((f x : ℂ) - (k : ℂ))/(2 : ℂ)^(p.eval x.length+1) := by
  obtain ⟨M, hM⟩ := (Counting.Bridge.CountingCookLevin.bits_inSharpP_iff_singleTapeSharpP f).mp hf
  refine ⟨M.time, query M, fp_query M, ?_⟩
  intro x k hl hu
  rw [hM x]
  exact query_amplitude M x k hl hu

end AmplitudeNorm.SharpPCountingCircuit
