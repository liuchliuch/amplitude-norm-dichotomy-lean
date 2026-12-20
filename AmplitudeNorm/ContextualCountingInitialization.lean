import AmplitudeNorm.ContextualCountingOracleReduction
import PlanarHom.UnaryPolynomialMachines

namespace AmplitudeNorm.ContextualCountingInitialization
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.ArithmeticCircuitPrimitives
open ContextualCountingOracleReduction

theorem twice_iterate (n : ℕ) : (fun m : ℕ => m+m)^[n] 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply',ih,pow_succ]; omega

/-- A polynomial-time literal binary power of two from a unary exponent. -/
theorem fp_powTwo : FP BitEncoding.unaryNat BitEncoding.nat (fun n => 2^n) := by
  have hb : FP BitEncoding.nat BitEncoding.nat (fun m : ℕ => m+m) :=
    ((fp_id BitEncoding.nat).pair (fp_id BitEncoding.nat)).comp PlanarHom.BinaryArithmetic.fp_addition
  let c := PlanarHom.BoundedIterationMachine.fromSeedComputer BitEncoding.nat (fun m : ℕ => m+m) 1
    (Classical.choice hb) (Polynomial.C 2*Polynomial.X+Polynomial.C 1) (by
      intro n i hi
      rw [twice_iterate]
      have h := PlanarHom.EncodingSizeBounds.nat_encoding_length_le_of_le_pow
        (show (2:ℕ)^i ≤ (2:ℕ)^n from Nat.pow_le_pow_right (by decide) hi)
      norm_num at h ⊢
      exact h)
  exact (show FP BitEncoding.unaryNat BitEncoding.nat (fun n => (fun m : ℕ => m+m)^[n] 1) from ⟨c⟩).congr twice_iterate

abbrev inputCodec := BitEncoding.unaryNat.prod stateCodec

def initialData (p : Polynomial ℕ) (x : PlanarHom.Complexity.Bits) : ℕ × ContextualCountingOracleReduction.State :=
  (p.eval x.length+1,(x,(0,(2:ℤ)^(p.eval x.length))))

theorem fp_initialData (p : Polynomial ℕ) : FP BitEncoding.bits inputCodec (initialData p) := by
  have hn : FP BitEncoding.bits BitEncoding.unaryNat (fun x : PlanarHom.Complexity.Bits => p.eval x.length) :=
    (show FP BitEncoding.bits BitEncoding.unaryNat (fun x : PlanarHom.Complexity.Bits => x.length) from
      ⟨PlanarHom.InputLengthMachine.computer BitEncoding.bits⟩).comp (PlanarHom.UnaryPolynomialMachines.fp_eval p)
  have hc := (hn.pair (fp_const BitEncoding.bits BitEncoding.unaryNat 1)).comp
    PlanarHom.UnaryPolynomialMachines.fp_add
  have hB := (hn.comp fp_powTwo).comp fp_nat_int
  have hB' : FP BitEncoding.bits BitEncoding.int (fun x : PlanarHom.Complexity.Bits => (2:ℤ)^(p.eval x.length)) :=
    hB.congr (by intro x; simp)
  exact hc.pair ((fp_id BitEncoding.bits).pair ((fp_const BitEncoding.bits BitEncoding.int 0).pair hB'))

def extract (s : ContextualCountingOracleReduction.State) : ℕ := s.2.1.natAbs

theorem fp_extract : FP stateCodec BitEncoding.nat extract :=
  ((fp_snd BitEncoding.bits CountingRecoveryMachine.intervalCodec).comp
    (fp_fst BitEncoding.int BitEncoding.int)).comp fp_int_natAbs

end AmplitudeNorm.ContextualCountingInitialization
