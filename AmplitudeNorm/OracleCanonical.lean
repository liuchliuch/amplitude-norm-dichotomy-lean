import PlanarHom.StructuralCodeNormalizers
import PlanarHom.RationalNormalizationMachine

/-! Canonical rational answers from every word accepted by the physical oracle
codec. Padded integer parts and nonreduced fractions are not excluded. -/
namespace AmplitudeNorm.OracleCanonical
open PlanarHom.Complexity PlanarHom.Complexity.BitEncoding
open Turing PlanarHom.MachineComposition

noncomputable def boolNormalizer : Normalizer BitEncoding.bool := by
  let c := transportInputComputer (ValidWord.encoding BitEncoding.bool)
    BitEncoding.bool BitEncoding.bool ValidWord.value
    (by
      intro w
      have h := w.decode_raw
      change (match w.raw with | [b] => some b | _ => none) = some w.value at h
      change [w.value] = w.raw
      cases hw : w.raw with
      | nil => rw [hw] at h; contradiction
      | cons b bs =>
        cases bs with
        | nil => rw [hw] at h; simpa using congrArg (fun z => [z]) (Option.some.inj h).symm
        | cons c cs => rw [hw] at h; contradiction)
    (Classical.choice (fp_id BitEncoding.bool))
  exact c

noncomputable def intNormalizer : Normalizer BitEncoding.int := by
  apply retractNormalizer (BitEncoding.bool.prod BitEncoding.nat)
    (fun z : ℤ => match z with | .ofNat n => (false,n) | .negSucc n => (true,n))
    (fun p => if p.1 then Int.negSucc p.2 else Int.ofNat p.2)
    (by intro z; cases z <;> rfl)
    (by rintro ⟨b,n⟩; cases b <;> rfl)
  exact prodNormalizer boolNormalizer natNormalizer

/-- One genuine finite TM2 for all successful rational decodings. Its input
encoding is exactly the original word, and its time is polynomial in that word. -/
noncomputable def ratNormalizer : Normalizer BitEncoding.rat := by
  let rawParts := retractWord (BitEncoding.int.prod BitEncoding.nat)
    (fun q : ℚ => (q.num,q.den)) (fun p => mkRat p.1 p.2) Rat.mkRat_self
  let parse := transportInputComputer (ValidWord.encoding BitEncoding.rat)
    (ValidWord.encoding (BitEncoding.int.prod BitEncoding.nat))
    (BitEncoding.int.prod BitEncoding.nat) rawParts (by intro w; rfl)
    (prodNormalizer intNormalizer natNormalizer)
  let c := composeComputers parse PlanarHom.BinaryArithmetic.rationalNormalizationComputable
  have he : (fun w : ValidWord BitEncoding.rat =>
      mkRat (rawParts w).value.1 (rawParts w).value.2) = ValidWord.value := by
    funext w
    exact (retractWord_value (BitEncoding.int.prod BitEncoding.nat)
      (fun q : ℚ => (q.num,q.den)) (fun p => mkRat p.1 p.2) Rat.mkRat_self w).symm
  change TM2ComputableInPolyTime (ValidWord.encoding BitEncoding.rat).encode
    BitEncoding.rat.encode (fun w => mkRat (rawParts w).value.1 (rawParts w).value.2) at c
  rw [he] at c
  exact c

/-- The promise is successful decoding only, not canonical encoding. -/
noncomputable def outputs (raw : Bits) (q : ℚ) (hd : BitEncoding.rat.decode raw = some q) :
    TM2OutputsInTime ratNormalizer.tm (raw.map ratNormalizer.inputAlphabet.symm)
      (some ((BitEncoding.rat.encode q).map ratNormalizer.outputAlphabet.symm))
      (ratNormalizer.time.eval raw.length) := by
  let w : ValidWord BitEncoding.rat := ⟨raw,⟨q,hd⟩⟩
  have hv : w.value = q := ValidWord.value_eq hd
  simpa only [Equiv.invFun_as_coe,BitEncoding.encode,ValidWord.encoding,ValidWord.raw,w,hv]
    using ratNormalizer.outputsFun w

end AmplitudeNorm.OracleCanonical
