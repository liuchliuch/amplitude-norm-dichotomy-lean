import AmplitudeNorm.CountingReferenceOracleReduction
import AmplitudeNorm.DataFieldCountingOracleReduction

/-! The final numerical bridge uses the actual Cook--Levin input arity, not
the much larger number of wires in the emitted reference circuit. -/
noncomputable section
namespace AmplitudeNorm.ResourceCountingTransfer
open PlanarHom Complexity SingleTapeNondeterministic
open PlanarHom.Complexity.PairProjectionMachines (fp_fst fp_snd)
open CountingRecovery ContextualCountingOracleReduction

/-- The unamplified, physically encoded reference query. -/
def reference (M : PolynomialMachine) : State → RelationalOracle.Instance CountingReferenceGates.library :=
  CountingReferenceOracleReduction.query M 1

/-- Seven additional bits compensate for the exact count denominator and the
`1/64` additive accuracy required by the adaptive recovery machine. -/
def precision (M : PolynomialMachine) (s : State) : ℕ :=
  (Counting.CookLevin.compile M s.1).arity+7

theorem precision_eq (M : PolynomialMachine) (s : State) :
    precision M s=M.time.eval s.1.length+7 := rfl

def denominator (M : PolynomialMachine) (s : State) : ℚ :=
  CountingReferenceOracleReduction.denominator M s.1

theorem fp_reference (M : PolynomialMachine) :
    FP stateCodec (RelationalOracle.circuitCodec CountingReferenceGates.library) (reference M) :=
  CountingReferenceOracleReduction.fp_query M 1

theorem fp_precision (M : PolynomialMachine) : FP stateCodec BitEncoding.unaryNat (precision M) := by
  have hx := fp_fst BitEncoding.bits CountingRecoveryMachine.intervalCodec
  have hn : FP BitEncoding.bits BitEncoding.unaryNat (fun x : List Bool => x.length) :=
    ⟨InputLengthMachine.computer BitEncoding.bits⟩
  have ht := hx.comp (hn.comp (UnaryPolynomialMachines.fp_eval M.time))
  exact ((ht.pair (fp_const _ BitEncoding.unaryNat 7)).comp UnaryPolynomialMachines.fp_add)

theorem fp_denominator (M : PolynomialMachine) : FP stateCodec BitEncoding.rat (denominator M) :=
  (fp_fst BitEncoding.bits CountingRecoveryMachine.intervalCodec).comp
    (CountingReferenceOracleReduction.fp_denominator M)

theorem denominator_pos (M : PolynomialMachine) (s : State) : 0 < denominator M s := by
  dsimp [denominator,CountingReferenceOracleReduction.denominator]
  positivity

theorem denominator_precision (M : PolynomialMachine) (s : State) :
    (denominator M s : ℝ)*(1/2:ℝ)^(precision M s)=1/64 := by
  rw [precision_eq]
  simp only [denominator,CountingReferenceOracleReduction.denominator,Rat.cast_pow,Rat.cast_ofNat]
  rw [pow_add,pow_add]
  have h : (2:ℝ)^(M.time.eval s.1.length)*(1/2:ℝ)^(M.time.eval s.1.length)=1 := by
    rw [← mul_pow]
    norm_num
  norm_num
  nlinarith

theorem reference_norm (M : PolynomialMachine) (x : List Bool) (I : Interval)
    (hI : Contains (M.count x) (2^(M.time.eval x.length)) I) (hlt : I.1<I.2) :
    (denominator M (x,I) : ℝ)*‖(reference M (x,I)).amplitude‖=
      (((M.count x : ℤ)-shift I : ℤ) : ℝ) := by
  rw [reference,CountingReferenceOracleReduction.query_cast M 1 x I hI hlt,pow_one,
    Complex.norm_ratCast]
  have hgap : (0:ℚ) ≤ (((M.count x : ℤ)-shift I : ℤ) : ℚ) := by
    exact_mod_cast (le_trans (by norm_num : (0:ℤ)≤1) (query_safe hI hlt).2.2)
  have hD := denominator_pos M (x,I)
  have hratio : (0:ℝ) ≤
      (((((M.count x : ℤ)-shift I : ℤ) : ℚ)/denominator M (x,I) : ℚ) : ℝ) := by
    exact_mod_cast div_nonneg hgap hD.le
  change (denominator M (x,I) : ℝ)*
    |(((((M.count x : ℤ)-shift I : ℤ) : ℚ)/denominator M (x,I) : ℚ) : ℝ)|=_
  rw [abs_of_nonneg hratio,Rat.cast_div,Rat.cast_intCast]
  have hd : (denominator M (x,I) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hD
  field_simp

/-- Reverse triangle inequality converts complex-amplitude error into the
modulus error consumed by the original physical relation oracle. -/
theorem rescaled_modulus_error (a b lam : ℂ) (D r ε : ℝ) (hD : 0≤D)
    (hb : D*‖b‖=r) (he : ‖lam⁻¹*a-b‖≤ε) :
    |D*‖a‖/‖lam‖-r|≤D*ε := by
  have hn : D*‖a‖/‖lam‖=D*‖lam⁻¹*a‖ := by
    simp only [norm_mul,norm_inv,div_eq_mul_inv]
    ring
  rw [hn,← hb,← mul_sub,abs_mul,abs_of_nonneg hD]
  exact mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans he) hD

theorem count_error_of_amplitude_error (M : PolynomialMachine) (x : List Bool) (I : Interval)
    (hI : Contains (M.count x) (2^(M.time.eval x.length)) I) (hlt : I.1<I.2)
    (a lam : ℂ) (he : ‖lam⁻¹*a-(reference M (x,I)).amplitude‖≤(1/2:ℝ)^(precision M (x,I))) :
    |(denominator M (x,I) : ℝ)*‖a‖/‖lam‖-
      (((M.count x : ℤ)-shift I : ℤ) : ℝ)|≤1/64 := by
  have hd : (0:ℝ)≤(denominator M (x,I) : ℝ) := by
    exact_mod_cast (denominator_pos M (x,I)).le
  simpa only [denominator_precision] using
    rescaled_modulus_error a (reference M (x,I)).amplitude lam (denominator M (x,I))
      (((M.count x : ℤ)-shift I : ℤ) : ℝ) ((1/2:ℝ)^(precision M (x,I))) hd
      (reference_norm M x I hI hlt) he

end AmplitudeNorm.ResourceCountingTransfer
