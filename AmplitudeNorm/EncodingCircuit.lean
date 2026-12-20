import AmplitudeNorm.CircuitCodec

/-! Constructive codec adapters. The rational codec is the vendored concrete
signed-numerator/positive-denominator binary encoding. The physical circuit
codec validates explicit ordered wire lists. -/
namespace AmplitudeNorm.RelationalOracle

/-- Discharge the rational component using the existing concrete binary codec. -/
def Encoding.ofCircuitCodec {G : Library}
    (circuitCodec : PlanarHom.Complexity.BitEncoding (Instance G)) : Encoding G where
  encode := circuitCodec.encode
  decode := circuitCodec.decode
  faithful := circuitCodec.decode_encode
  encodeRat := PlanarHom.Complexity.BitEncoding.rat.encode
  decodeRat := PlanarHom.Complexity.BitEncoding.rat.decode
  faithfulRat := PlanarHom.Complexity.BitEncoding.rat.decode_encode

@[simp] theorem Encoding.ofCircuitCodec_rat_roundtrip {G : Library}
    (circuitCodec : PlanarHom.Complexity.BitEncoding (Instance G)) (z : ℚ) :
    (Encoding.ofCircuitCodec circuitCodec).decodeRat
      ((Encoding.ofCircuitCodec circuitCodec).encodeRat z) = some z :=
  (Encoding.ofCircuitCodec circuitCodec).faithfulRat z

/-- Fully specified faithful physical-instance and rational binary interface. -/
def physicalEncoding (G : Library) : Encoding G :=
  Encoding.ofCircuitCodec (circuitCodec G)

end AmplitudeNorm.RelationalOracle
