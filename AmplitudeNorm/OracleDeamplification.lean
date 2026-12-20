import AmplitudeNorm.RationalRootMachine
import AmplitudeNorm.CountingRecovery
import AmplitudeNorm.FixedFieldRelativeModulus

/-! Rational postprocessing for a constant-factor oracle on a tensor power.
The oracle's promise is used only at strictly nonzero amplitude. The real
normalized quantity is converted to a rational interval witness, never cast
as though it were rational. -/
namespace AmplitudeNorm.OracleDeamplification
open PlanarHom PlanarHom.Complexity PlanarHom.ArithmeticCircuitPrimitives
open PlanarHom.RationalCircuits PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.BinaryArithmetic

/-- A fixed positive amplification degree exists for every fixed oracle factor. -/
theorem exists_degree (K : ℝ) (hK : 1 < K) :
    ∃ t : ℕ, 1 ≤ t ∧ K ≤ (33 / 32 : ℝ) ^ t := by
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 33 / 32)
  refine ⟨t, ?_, ht.le⟩
  by_contra h
  have : t = 0 := by omega
  simp only [this, pow_zero] at ht
  linarith

/-- Inputs are the rational normalization D, oracle answer q, and scalar
modulus approximation ell. All three use the standard canonical encoding. -/
abbrev Input := ℚ × (ℚ × ℚ)
def encoding : BitEncoding Input := BitEncoding.rat.prod (BitEncoding.rat.prod BitEncoding.rat)

def postprocess (t : ℕ) (p : Input) : ℚ :=
  p.1 * RationalRootMachine.root t p.2.1 7 / p.2.2

/-- Actual TM2 polynomial time, including root extraction and rational arithmetic. -/
theorem fp_postprocess (t : ℕ) : FP encoding BitEncoding.rat (postprocess t) := by
  have hD := fp_fst BitEncoding.rat (BitEncoding.rat.prod BitEncoding.rat)
  have hv := fp_snd BitEncoding.rat (BitEncoding.rat.prod BitEncoding.rat)
  have hq := hv.comp (fp_fst _ _)
  have hl := hv.comp (fp_snd _ _)
  have hy := (hq.pair (fp_const _ BitEncoding.unaryNat 7)).comp (RationalRootMachine.fp_root t)
  exact (((hD.pair hy).comp fp_rational_multiplication).pair hl).comp fp_rational_division

theorem postprocess_nonnegative (t : ℕ) (D q ell : ℚ) (hD : 0 ≤ D) (hell : 0 ≤ ell) :
    0 ≤ postprocess t (D, q, ell) :=
  div_nonneg (mul_nonneg hD (RationalRootMachine.root_nonnegative t q 7)) hell

/-- Strictly positive amplitude forces a strictly positive answer. No promise
at a zero-amplitude query appears anywhere in the argument. -/
theorem oracle_answer_positive (t : ℕ) (A K : ℝ) (hA : 0 < A) (hK : 0 < K)
    (q : ℚ) (hl : A ^ t / K ≤ (q : ℝ)) : 0 < q := by
  have h : (0 : ℝ) < q := (div_pos (pow_pos hA t) hK).trans_le hl
  exact_mod_cast h

/-- Exact real roots remove the fixed oracle distortion after amplification. -/
theorem real_root_bounds (t : ℕ) (ht : 1 ≤ t) (A K : ℝ) (hA : 0 < A)
    (hK : 0 < K) (hamp : K ≤ (33 / 32 : ℝ) ^ t) (q : ℚ)
    (hl : A ^ t / K ≤ (q : ℝ)) (hu : (q : ℝ) ≤ K * A ^ t)
    (x : ℝ) (hx : 0 ≤ x) (he : x ^ t = q) :
    (32 / 33 : ℝ) * A ≤ x ∧ x ≤ (33 / 32 : ℝ) * A := by
  have hA0 : 0 ≤ A := hA.le
  have hb : (0 : ℝ) < 33 / 32 := by norm_num
  constructor
  · have hpow : (A / (33 / 32 : ℝ)) ^ t ≤ x ^ t := by
      rw [div_pow, he]
      exact (div_le_div_of_nonneg_left (pow_nonneg hA0 t) hK hamp).trans hl
    have h := (pow_le_pow_iff_left₀ (div_nonneg hA0 hb.le) hx (by omega)).mp hpow
    convert h using 1; ring
  · have hpow : x ^ t ≤ ((33 / 32 : ℝ) * A) ^ t := by
      rw [he, mul_pow]
      exact hu.trans (mul_le_mul_of_nonneg_right hamp (pow_nonneg hA0 t))
    exact (pow_le_pow_iff_left₀ hx (mul_nonneg hb.le hA0) (by omega)).mp hpow

/-- The executable rational root, at constant unary precision seven, has
explicit rational distortion bounds. -/
theorem machine_root_bounds (t : ℕ) (ht : 1 ≤ t) (A K : ℝ) (hA : 0 < A)
    (hK : 0 < K) (hamp : K ≤ (33 / 32 : ℝ) ^ t) (q : ℚ)
    (hl : A ^ t / K ≤ (q : ℝ)) (hu : (q : ℝ) ≤ K * A ^ t) :
    (32 / 33 : ℝ) * A ≤ (RationalRootMachine.root t q 7 : ℝ) ∧
      (RationalRootMachine.root t q 7 : ℝ) ≤ (4257 / 4096 : ℝ) * A := by
  have hq := oracle_answer_positive t A K hA hK q hl
  obtain ⟨x, hx, he⟩ := RationalRootMachine.exists_nonnegative_root (t-1) q hq.le
  have he' : x ^ t = q := by simpa only [Nat.sub_add_cancel ht] using he
  have hxB := real_root_bounds t ht A K hA hK hamp q hl hu x hx he'
  have hy := RationalRootMachine.root_bounds_relative t ht q hq.le x hx he' 7
  norm_num at hy
  exact ⟨hxB.1.trans hy.1, by nlinarith [hxB.2, hy.2]⟩

/-- Scalar relative error guarantees that division by its rational estimate
is well defined and preserves positivity. -/
theorem scalar_bounds (L : ℝ) (hL : 0 < L) (ell : ℚ)
    (he : |(ell : ℝ) - L| ≤ L / 128) :
    0 < ell ∧ (127 / 128 : ℝ) * L ≤ ell ∧ (ell : ℝ) ≤ (129 / 128 : ℝ) * L := by
  obtain ⟨hl, hu⟩ := abs_le.mp he
  have hp : (0 : ℝ) < ell := by linarith
  exact ⟨by exact_mod_cast hp, by linarith, by linarith⟩

/-- Exact rational constants leave room inside 17/16 after both root extraction
and scalar normalization: 4096/4257 ≤ r/v ≤ 4257/4064. -/
theorem normalization_bounds (D A L y ell : ℝ) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hL : 0 < L) (hell : 0 < ell)
    (hylo : (32 / 33 : ℝ) * A ≤ y) (hyhi : y ≤ (4257 / 4096 : ℝ) * A)
    (hello : (127 / 128 : ℝ) * L ≤ ell) (helhi : ell ≤ (129 / 128 : ℝ) * L) :
    (4096 / 4257 : ℝ) * (D * A / L) ≤ D * y / ell ∧
      D * y / ell ≤ (4257 / 4064 : ℝ) * (D * A / L) := by
  have hAL : 0 ≤ A * L := mul_nonneg hA hL.le
  have hyLlo := mul_le_mul_of_nonneg_right hylo hL.le
  have hyLhi := mul_le_mul_of_nonneg_right hyhi hL.le
  have heAlo := mul_le_mul_of_nonneg_left hello hA
  have heAhi := mul_le_mul_of_nonneg_left helhi hA
  have hlo : (4096 / 4257 : ℝ) * (A / L) ≤ y / ell := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hL hell).mpr
    nlinarith
  have hhi : y / ell ≤ (4257 / 4064 : ℝ) * (A / L) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hell hL).mpr
    nlinarith
  constructor
  · convert mul_le_mul_of_nonneg_left hlo hD using 1 <;> ring
  · convert mul_le_mul_of_nonneg_left hhi hD using 1 <;> ring

/-- The numerical relationship required by the interval counting reduction,
for the actual rational FP output and the potentially irrational target v. -/
theorem postprocess_factor (t : ℕ) (ht : 1 ≤ t) (D q ell : ℚ)
    (hD : 0 ≤ D) (A K L : ℝ) (hA : 0 < A) (hK : 0 < K) (hL : 0 < L)
    (hamp : K ≤ (33 / 32 : ℝ) ^ t)
    (hl : A ^ t / K ≤ (q : ℝ)) (hu : (q : ℝ) ≤ K * A ^ t)
    (hell : |(ell : ℝ) - L| ≤ L / 128) :
    (postprocess t (D, q, ell) : ℝ) / (17 / 16) ≤ (D : ℝ) * A / L ∧
      (D : ℝ) * A / L ≤ (17 / 16) * (postprocess t (D, q, ell) : ℝ) := by
  have hy := machine_root_bounds t ht A K hA hK hamp q hl hu
  have he := scalar_bounds L hL ell hell
  have hD' : (0 : ℝ) ≤ D := by exact_mod_cast hD
  have he' : (0 : ℝ) < ell := by exact_mod_cast he.1
  have hh := normalization_bounds (D : ℝ) A L (RationalRootMachine.root t q 7 : ℝ)
    (ell : ℝ) hD' hA.le hL he' hy.1 hy.2 he.2.1 he.2.2
  have hv : 0 ≤ (D : ℝ) * A / L := div_nonneg (mul_nonneg hD' hA.le) hL.le
  simp only [postprocess, Rat.cast_div, Rat.cast_mul]
  constructor <;> nlinarith [hh.1, hh.2]

/-- Intersecting two rational intervals supplies a rational witness, even
when their shared witness v is irrational. -/
def rationalWitness (q r : ℚ) : ℚ := max (q - 1 / 64) (r / (17 / 16))

theorem rationalWitness_spec (q r : ℚ) (v : ℝ)
    (he : |v - (q : ℝ)| ≤ 1 / 64)
    (hl : (r : ℝ) / (17 / 16) ≤ v) (hu : v ≤ (17 / 16) * (r : ℝ)) :
    |rationalWitness q r - q| ≤ 1 / 64 ∧
      r / (17 / 16) ≤ rationalWitness q r ∧ rationalWitness q r ≤ (17 / 16) * r := by
  have hve := abs_le.mp he
  have h1 : q - 1 / 64 ≤ (17 / 16 : ℚ) * r := by
    have hh : (q : ℝ) - 1 / 64 ≤ (17 / 16 : ℝ) * r := by linarith
    have hh' : ((q - 1 / 64 : ℚ) : ℝ) ≤ (((17 / 16 : ℚ) * r : ℚ) : ℝ) := by
      push_cast; exact hh
    exact_mod_cast hh'
  have h2 : r / (17 / 16 : ℚ) ≤ q + 1 / 64 := by
    have hh : ((r / (17 / 16 : ℚ) : ℚ) : ℝ) ≤ ((q + 1 / 64 : ℚ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hh
  have h3 : r / (17 / 16 : ℚ) ≤ (17 / 16 : ℚ) * r := by
    have hh : ((r / (17 / 16 : ℚ) : ℚ) : ℝ) ≤ (((17 / 16 : ℚ) * r : ℚ) : ℝ) := by
      push_cast; exact hl.trans hu
    exact_mod_cast hh
  have hzlo : q - 1 / 64 ≤ rationalWitness q r := le_max_left _ _
  have hzhi : rationalWitness q r ≤ q + 1 / 64 := max_le (by linarith) h2
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, le_max_right _ _, max_le h1 h3⟩

/-- Real normalized physical amplitudes imply the existing rational EstimateLaw. -/
theorem estimateLaw_of_real_witness (N B : ℤ) (estimate : CountingRecovery.Interval → ℚ)
    (h : ∀ I, CountingRecovery.Contains N B I → I.1 < I.2 → ∃ v : ℝ,
      |v - ((N - CountingRecovery.shift I : ℤ) : ℝ)| ≤ 1 / 64 ∧
      (estimate I : ℝ) / (17 / 16) ≤ v ∧ v ≤ (17 / 16) * (estimate I : ℝ)) :
    CountingRecovery.EstimateLaw N B estimate := by
  intro I hI hne
  obtain ⟨v, he, hl, hu⟩ := h I hI hne
  refine ⟨rationalWitness ((N - CountingRecovery.shift I : ℤ) : ℚ) (estimate I), ?_⟩
  apply rationalWitness_spec _ _ v _ hl hu
  simpa only [Rat.cast_intCast] using he



/-- The scalar-modulus routine is itself the proved fixed-field FP algorithm,
not an additional efficient-arithmetic hypothesis. -/
noncomputable def fieldPostprocess (G : Library) (t : ℕ)
    (p : ℚ × (ℚ × G.fixedField)) : ℚ :=
  postprocess t (p.1, p.2.1, G.relativeModulusAlgorithm.approximate p.2.2 7)

noncomputable def fieldEncoding (G : Library) : BitEncoding (ℚ × (ℚ × G.fixedField)) :=
  BitEncoding.rat.prod (BitEncoding.rat.prod G.fieldEncoding)

theorem fp_fieldPostprocess (G : Library) (t : ℕ) :
    FP (fieldEncoding G) BitEncoding.rat (fieldPostprocess G t) := by
  have hD := fp_fst BitEncoding.rat (BitEncoding.rat.prod G.fieldEncoding)
  have hv := fp_snd BitEncoding.rat (BitEncoding.rat.prod G.fieldEncoding)
  have hq := hv.comp (fp_fst _ _)
  have hlam := hv.comp (fp_snd _ _)
  have hell := (hlam.pair (fp_const _ BitEncoding.unaryNat 7)).comp G.relativeModulus_fp
  exact (hD.pair (hq.pair hell)).comp (fp_postprocess t)

theorem fieldPostprocess_factor (G : Library) (t : ℕ) (ht : 1 ≤ t)
    (D q : ℚ) (hD : 0 ≤ D) (lam : G.fixedField) (hlam : lam ≠ 0)
    (a : ℂ) (ha : a ≠ 0) (K : ℝ) (hK : 0 < K)
    (hamp : K ≤ (33 / 32 : ℝ) ^ t)
    (hl : ‖a‖ ^ t / K ≤ (q : ℝ)) (hu : (q : ℝ) ≤ K * ‖a‖ ^ t) :
    (fieldPostprocess G t (D, q, lam) : ℝ) / (17 / 16) ≤ (D : ℝ) * ‖a‖ / ‖(lam : ℂ)‖ ∧
      (D : ℝ) * ‖a‖ / ‖(lam : ℂ)‖ ≤ (17 / 16) * (fieldPostprocess G t (D, q, lam) : ℝ) := by
  have hlam' : (lam : ℂ) ≠ 0 := by
    intro h
    apply hlam
    exact Subtype.ext h
  apply postprocess_factor t ht D q _ hD ‖a‖ K ‖(lam : ℂ)‖
    (norm_pos_iff.mpr ha) hK (norm_pos_iff.mpr hlam') hamp hl hu
  simpa only [show (2 : ℝ)^7 = 128 by norm_num] using G.relativeModulus_relative_error lam 7

/-- Directly consume the original nonzero norm-approximation relation at the
amplified physical amplitude b. Its tensor semantics supplies hpower upstream. -/
theorem fieldPostprocess_factor_of_normApprox (G : Library) (t : ℕ) (ht : 1 ≤ t)
    (D q : ℚ) (hD : 0 ≤ D) (lam : G.fixedField) (hlam : lam ≠ 0)
    (a b : ℂ) (ha : a ≠ 0) (hpower : ‖b‖ = ‖a‖ ^ t)
    (K : ℝ) (hK : 0 < K) (hamp : K ≤ (33 / 32 : ℝ) ^ t)
    (hquery : NormApprox K b q) :
    b ≠ 0 ∧ 0 < q ∧
      (fieldPostprocess G t (D, q, lam) : ℝ) / (17 / 16) ≤ (D : ℝ) * ‖a‖ / ‖(lam : ℂ)‖ ∧
      (D : ℝ) * ‖a‖ / ‖(lam : ℂ)‖ ≤ (17 / 16) * (fieldPostprocess G t (D, q, lam) : ℝ) := by
  have hA := norm_pos_iff.mpr ha
  have hb : b ≠ 0 := norm_pos_iff.mp (by rw [hpower]; exact pow_pos hA t)
  have hbounds := hquery.2 hb
  rw [hpower] at hbounds
  exact ⟨hb, oracle_answer_positive t ‖a‖ K hA hK q hbounds.1,
    fieldPostprocess_factor G t ht D q hD lam hlam a ha K hK hamp hbounds.1 hbounds.2⟩

/-- Complete numerical bridge from nonzero physical queries and scalar field
data to the rational counting recovery law. Query construction is independent. -/
theorem estimateLaw_fieldPostprocess (G : Library) (N B : ℤ) (t : ℕ) (ht : 1 ≤ t)
    (K : ℝ) (hK : 0 < K) (hamp : K ≤ (33 / 32 : ℝ) ^ t)
    (D answer : CountingRecovery.Interval → ℚ)
    (lam : CountingRecovery.Interval → G.fixedField)
    (amplitude amplified : CountingRecovery.Interval → ℂ)
    (h : ∀ I, CountingRecovery.Contains N B I → I.1 < I.2 →
      0 ≤ D I ∧ lam I ≠ 0 ∧ amplitude I ≠ 0 ∧
      ‖amplified I‖ = ‖amplitude I‖ ^ t ∧ NormApprox K (amplified I) (answer I) ∧
      |(D I : ℝ) * ‖amplitude I‖ / ‖(lam I : ℂ)‖ -
        ((N - CountingRecovery.shift I : ℤ) : ℝ)| ≤ 1 / 64) :
    CountingRecovery.EstimateLaw N B
      (fun I => fieldPostprocess G t (D I, answer I, lam I)) := by
  apply estimateLaw_of_real_witness
  intro I hI hne
  obtain ⟨hD, hl, ha, hp, hq, he⟩ := h I hI hne
  have hf := fieldPostprocess_factor_of_normApprox G t ht (D I) (answer I) hD
    (lam I) hl (amplitude I) (amplified I) ha hp K hK hamp hq
  exact ⟨(D I : ℝ) * ‖amplitude I‖ / ‖(lam I : ℂ)‖, he, hf.2.2.1, hf.2.2.2⟩



/-- The shift gap alone proves the original amplitude is nonzero, before
consulting any oracle promise. This also applies if the scalar division is zero. -/
theorem amplitude_ne_zero_of_error (D L target : ℝ) (a : ℂ) (htarget : 1 ≤ target)
    (he : |D * ‖a‖ / L - target| ≤ 1 / 64) : a ≠ 0 := by
  intro ha
  simp only [ha, _root_.norm_zero, mul_zero, zero_div, zero_sub, abs_neg] at he
  linarith [le_abs_self target]

/-- The upstream query builder only needs its normalized error certificate;
nonzero original and amplified amplitudes follow from the counting shift. -/
theorem estimateLaw_fieldPostprocess_from_error (G : Library) (N B : ℤ) (t : ℕ) (ht : 1 ≤ t)
    (K : ℝ) (hK : 0 < K) (hamp : K ≤ (33 / 32 : ℝ) ^ t)
    (D answer : CountingRecovery.Interval → ℚ)
    (lam : CountingRecovery.Interval → G.fixedField)
    (amplitude amplified : CountingRecovery.Interval → ℂ)
    (h : ∀ I, CountingRecovery.Contains N B I → I.1 < I.2 →
      0 ≤ D I ∧ lam I ≠ 0 ∧
      ‖amplified I‖ = ‖amplitude I‖ ^ t ∧ NormApprox K (amplified I) (answer I) ∧
      |(D I : ℝ) * ‖amplitude I‖ / ‖(lam I : ℂ)‖ -
        ((N - CountingRecovery.shift I : ℤ) : ℝ)| ≤ 1 / 64) :
    CountingRecovery.EstimateLaw N B
      (fun I => fieldPostprocess G t (D I, answer I, lam I)) := by
  apply estimateLaw_fieldPostprocess G N B t ht K hK hamp D answer lam amplitude amplified
  intro I hI hne
  obtain ⟨hD, hl, hp, hq, he⟩ := h I hI hne
  have htarg : (1 : ℝ) ≤ ((N - CountingRecovery.shift I : ℤ) : ℝ) := by
    exact_mod_cast (CountingRecovery.query_safe hI hne).2.2
  exact ⟨hD, hl, amplitude_ne_zero_of_error _ _ _ _ htarg he, hp, hq, he⟩

end AmplitudeNorm.OracleDeamplification
