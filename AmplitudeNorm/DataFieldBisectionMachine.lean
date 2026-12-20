import AmplitudeNorm.DataFieldApproximation
import AmplitudeNorm.AlgebraicBisectionMachine

/-! Actual unary-precision TM2 approximation of numerical data-field coordinates. -/
namespace AmplitudeNorm.DataFieldBisectionMachine
open scoped BigOperators
open DataFieldApproximation AlgebraicBisectionMachine
open PlanarHom PlanarHom.Complexity PlanarHom.ArithmeticCircuitPrimitives
open PlanarHom.BinaryArithmetic
open PlanarHom.RationalCircuits PlanarHom.Complexity.PairProjectionMachines

/-- Fixed-field real-part approximation is polynomial-time in the actual
coordinate code and unary precision, with the earlier proved semantic error. -/
theorem fp_approximateReal (G : AlgebraicDataField) :
    FP (G.fieldEncoding.prod BitEncoding.unaryNat) BitEncoding.rat
      (fun p : G.fixedField × ℕ => approximateReal G p.1 p.2) := by
  apply FiniteRationalCircuits.fp_sum
  intro i
  have hq := (fp_fst G.fieldEncoding BitEncoding.unaryNat).comp
    (FixedFieldArithmetic.fp_coordinate G.fieldBasis i)
  have hr := (fp_snd G.fieldEncoding BitEncoding.unaryNat).comp
    (fp_polynomial_bisect_lower (basisRealCertificate G i).polynomial
      (basisRealCertificate G i).lower (basisRealCertificate G i).upper)
  exact (hq.pair hr).comp fp_rational_multiplication

theorem fp_approximateImag (G : AlgebraicDataField) :
    FP (G.fieldEncoding.prod BitEncoding.unaryNat) BitEncoding.rat
      (fun p : G.fixedField × ℕ => approximateImag G p.1 p.2) := by
  apply FiniteRationalCircuits.fp_sum
  intro i
  have hq := (fp_fst G.fieldEncoding BitEncoding.unaryNat).comp
    (FixedFieldArithmetic.fp_coordinate G.fieldBasis i)
  have hr := (fp_snd G.fieldEncoding BitEncoding.unaryNat).comp
    (fp_polynomial_bisect_lower (basisImagCertificate G i).polynomial
      (basisImagCertificate G i).lower (basisImagCertificate G i).upper)
  exact (hq.pair hr).comp fp_rational_multiplication

/-- Output consists of two exact rational codes, not a real-valued oracle. -/
theorem fp_approximatePair (G : AlgebraicDataField) :
    FP (G.fieldEncoding.prod BitEncoding.unaryNat) (BitEncoding.rat.prod BitEncoding.rat)
      (fun p : G.fixedField × ℕ => (approximateReal G p.1 p.2, approximateImag G p.1 p.2)) :=
  (fp_approximateReal G).pair (fp_approximateImag G)

end AmplitudeNorm.DataFieldBisectionMachine
