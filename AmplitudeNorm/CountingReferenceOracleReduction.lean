import AmplitudeNorm.CountingOracleReduction
import AmplitudeNorm.CountingPowerCircuit
import AmplitudeNorm.OracleDeamplification

namespace AmplitudeNorm.CountingReferenceOracleReduction
open PlanarHom.Complexity PlanarHom.SingleTapeNondeterministic
open PlanarHom.Complexity.PairProjectionMachines PlanarHom.ArithmeticCircuitPrimitives
open CountingRecovery ContextualCountingOracleReduction CountingReferenceGates

def denominator (M : PolynomialMachine) (x : List Bool) : ℚ := 2^(M.time.eval x.length+1)

noncomputable def query (M : PolynomialMachine) (t : ℕ) (s : ContextualCountingOracleReduction.State) :
    RelationalOracle.Instance library := CountingPowerCircuit.query M t (s.1,shift s.2)

def post (M : PolynomialMachine) (t : ℕ) (p : ContextualCountingOracleReduction.State × ℚ) : ℚ :=
  OracleDeamplification.postprocess t (denominator M p.1.1,p.2,1)

theorem fp_denominator (M : PolynomialMachine) : FP BitEncoding.bits BitEncoding.rat (denominator M) := by
  have hn : FP BitEncoding.bits BitEncoding.unaryNat (fun x : List Bool => M.time.eval x.length) :=
    (show FP BitEncoding.bits BitEncoding.unaryNat (fun x : List Bool => x.length) from
      ⟨PlanarHom.InputLengthMachine.computer BitEncoding.bits⟩).comp (PlanarHom.UnaryPolynomialMachines.fp_eval M.time)
  have hn1 := (hn.pair (fp_const _ BitEncoding.unaryNat 1)).comp PlanarHom.UnaryPolynomialMachines.fp_add
  exact (((hn1.comp ContextualCountingInitialization.fp_powTwo).comp fp_nat_int).comp fp_int_rat).congr
    (by intro x; simp [denominator])

theorem fp_query (M : PolynomialMachine) (t : ℕ) :
    FP stateCodec (RelationalOracle.circuitCodec library) (query M t) :=
  ((fp_fst BitEncoding.bits CountingRecoveryMachine.intervalCodec).pair
    ((fp_snd BitEncoding.bits CountingRecoveryMachine.intervalCodec).comp CountingUpdateMachine.fp_shift)).comp
    (CountingPowerCircuit.fp_query M t)

theorem fp_post (M : PolynomialMachine) (t : ℕ) :
    FP (stateCodec.prod BitEncoding.rat) BitEncoding.rat (post M t) := by
  have hx := (fp_fst stateCodec BitEncoding.rat).comp
    (fp_fst BitEncoding.bits CountingRecoveryMachine.intervalCodec)
  exact ((hx.comp (fp_denominator M)).pair
    ((fp_snd stateCodec BitEncoding.rat).pair (fp_const _ BitEncoding.rat 1))).comp
    (OracleDeamplification.fp_postprocess t)

theorem count_bound (M : PolynomialMachine) (x : List Bool) :
    M.count x ≤ (2:ℕ)^(M.time.eval x.length) := by
  simpa only [Counting.CookLevin.compile_count,Counting.CookLevin.compile,
    Counting.CookLevin.Instance.arity] using
    Counting.CookLevin.Instance.count_le (Counting.CookLevin.compile M x)

theorem query_cast (M : PolynomialMachine) (t : ℕ) (x : List Bool) (I : Interval)
    (hI : Contains (M.count x) (2^(M.time.eval x.length)) I) (hlt : I.1 < I.2) :
    (query M t (x,I)).amplitude =
      (((((M.count x : ℤ)-shift I : ℤ) : ℚ)/denominator M x : ℚ) : ℂ)^t := by
  have hs := query_safe hI hlt
  rw [query,CountingPowerCircuit.query_amplitude M t x (shift I) hs.1 hs.2.1]
  simp [denominator]

theorem query_nonzero (M : PolynomialMachine) (t : ℕ) (x : List Bool) (I : Interval)
    (hI : Contains (M.count x) (2^(M.time.eval x.length)) I) (hlt : I.1 < I.2) :
    (query M t (x,I)).amplitude ≠ 0 := by
  rw [query_cast M t x I hI hlt]
  apply pow_ne_zero
  rw [Rat.cast_div]
  apply div_ne_zero
  · have hg : (0:ℤ) < (M.count x : ℤ)-shift I := lt_of_lt_of_le (by norm_num) (query_safe hI hlt).2.2
    exact_mod_cast ne_of_gt hg
  · simp [denominator]

theorem accurate (M : PolynomialMachine) (t : ℕ) (ht : 1 ≤ t)
    (K : ℝ) (hK : 1 < K) (hamp : K ≤ (33/32:ℝ)^t)
    (x : List Bool) (I : Interval) (z : ℚ)
    (hI : Contains (M.count x) (2^(M.time.eval x.length)) I) (hlt : I.1 < I.2)
    (hz : NormApprox K (query M t (x,I)).amplitude z) :
    ∃w : ℚ, |w - (((M.count x : ℤ)-shift I : ℤ) : ℚ)| ≤ 1/64 ∧
      post M t ((x,I),z)/(17/16) ≤ w ∧ w ≤ (17/16)*post M t ((x,I),z) := by
  let gap : ℚ := ((M.count x : ℤ)-shift I : ℤ)
  let D := denominator M x
  have hD : (0:ℚ) < D := by dsimp [D,denominator]; positivity
  have hgap : (0:ℚ) < gap := by
    dsimp only [gap]
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℤ)<1) (query_safe hI hlt).2.2)
  have hA : (0:ℝ) < ((gap/D : ℚ) : ℝ) := by exact_mod_cast div_pos hgap hD
  have hnorm : ‖(query M t (x,I)).amplitude‖ = (((gap/D : ℚ) : ℝ))^t := by
    rw [query_cast M t x I hI hlt,norm_pow,Complex.norm_ratCast,abs_of_pos hA]
  have hab := hz.2 (query_nonzero M t x I hI hlt)
  rw [hnorm] at hab
  have hf := OracleDeamplification.postprocess_factor t ht D z 1 hD.le
    ((gap/D : ℚ) : ℝ) K 1 hA (lt_trans (by norm_num) hK) (by norm_num) hamp
    hab.1 hab.2 (by norm_num)
  have he : (D:ℝ)*((gap/D : ℚ):ℝ)/1 = (gap:ℝ) := by
    push_cast
    field_simp
  rw [he] at hf
  refine ⟨gap,by simp [gap],?_,?_⟩
  · have hh : ((post M t ((x,I),z)/(17/16):ℚ):ℝ) ≤ (gap:ℝ) := by
      simpa only [post,D,Rat.cast_div,Rat.cast_ofNat] using hf.1
    exact_mod_cast hh
  · have hh : (gap:ℝ) ≤ (((17/16)*post M t ((x,I),z):ℚ):ℝ) := by
      simpa only [post,D,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using hf.2
    exact_mod_cast hh

/-- Actual #P hardness for the complete reference gate library and physical
relation, with arbitrary accepted rational encodings and unrestricted zeros. -/
theorem sharpP_hard (K : ℝ) (hK : 1 < K) : TargetStatement.NormRelationSharpPHard library K := by
  intro f hf
  obtain ⟨M,hM⟩ := (Counting.Bridge.CountingCookLevin.bits_inSharpP_iff_singleTapeSharpP f).mp hf
  obtain ⟨t,ht,hamp⟩ := OracleDeamplification.exists_degree K hK
  have hcount : f = M.count := funext hM
  rw [hcount]
  exact ⟨CountingOracleReduction.machine library M.time (query M t) (post M t) (fp_query M t) (fp_post M t),
    CountingOracleReduction.computes_unrestrictedZero library K M.count M.time (count_bound M)
      (query M t) (post M t) (fp_query M t) (fp_post M t) (query_nonzero M t)
      (accurate M t ht K hK hamp)⟩

end AmplitudeNorm.CountingReferenceOracleReduction
