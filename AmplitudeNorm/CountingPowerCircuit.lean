import AmplitudeNorm.CircuitTensorMachine
import AmplitudeNorm.SharpPCountingCircuit

namespace AmplitudeNorm.CountingPowerCircuit
open PlanarHom.Complexity PlanarHom.SingleTapeNondeterministic
open CountingReferenceGates

noncomputable def query (M : PolynomialMachine) (t : ℕ) (p : List Bool × ℤ) :
    RelationalOracle.Instance library := CircuitTensorMachine.power (SharpPCountingCircuit.query M p) t

theorem fp_query (M : PolynomialMachine) (t : ℕ) :
    FP SharpPCountingCircuit.queryInputEncoding (RelationalOracle.circuitCodec library) (query M t) :=
  (SharpPCountingCircuit.fp_query M).comp (CircuitTensorMachine.fp_power library t)

theorem query_amplitude (M : PolynomialMachine) (t : ℕ) (x : List Bool) (k : ℤ)
    (hl : -((2 : ℤ)^(M.time.eval x.length)) ≤ k)
    (hu : k ≤ (2 : ℤ)^(M.time.eval x.length)) :
    (query M t (x,k)).amplitude =
      (((M.count x : ℂ)-(k : ℂ))/(2 : ℂ)^(M.time.eval x.length+1))^t := by
  rw [query, CircuitTensorMachine.power_amplitude, SharpPCountingCircuit.query_amplitude M x k hl hu]

end AmplitudeNorm.CountingPowerCircuit
