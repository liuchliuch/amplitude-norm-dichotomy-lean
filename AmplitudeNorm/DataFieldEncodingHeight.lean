import AmplitudeNorm.DataFieldSeparation
import AmplitudeNorm.DataFieldApproximation
import AmplitudeNorm.DataFieldModulusMachine
import PlanarHom.BinarySubtractionBits

/-! Bounds from the literal canonical binary coordinate encoding. -/
noncomputable section
open scoped BigOperators
namespace AmplitudeNorm
namespace DataFieldEncodingHeight
open PlanarHom Complexity BinaryArithmetic FieldCoordinateCertificates

private theorem nat_bound (n : ℕ) : n < 2 ^ (BitEncoding.nat.encode n).length := by
  simpa only [BitEncoding.nat, bitValue_encodeNat] using
    bitValue_lt_pow_length (Computability.encodeNat n)

private theorem int_bound (z : ℤ) : z.natAbs ≤ 2 ^ (BitEncoding.int.encode z).length := by
  cases z with
  | ofNat n =>
    have h := nat_bound n
    simp only [BitEncoding.int, BitEncoding.retract, BitEncoding.prod_length,
      BitEncoding.bool, List.length_cons, List.length_nil]
    exact h.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  | negSucc n =>
    have h := nat_bound n
    simp only [BitEncoding.int, BitEncoding.retract, BitEncoding.prod_length,
      BitEncoding.bool, List.length_cons, List.length_nil, Int.natAbs_negSucc]
    exact (show n + 1 ≤ 2 ^ (BitEncoding.nat.encode n).length by omega).trans
      (Nat.pow_le_pow_right (by omega) (by omega))

private theorem rat_bounds (q : ℚ) :
    q.num.natAbs ≤ 2 ^ (BitEncoding.rat.encode q).length ∧
    q.den ≤ 2 ^ (BitEncoding.rat.encode q).length := by
  have hn := int_bound q.num
  have hd := (nat_bound q.den).le
  have hl : (BitEncoding.rat.encode q).length =
      2 * (BitEncoding.int.encode q.num).length + (BitEncoding.nat.encode q.den).length + 1 :=
    BitEncoding.prod_length _ _ _
  constructor
  · exact hn.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact hd.trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem mem_length_le_frames {w : List Bool} {ws : List (List Bool)}
    (h : w ∈ ws) : w.length ≤ (BitEncoding.frames ws).length := by
  induction ws with
  | nil => simp at h
  | cons v vs ih =>
    simp only [List.mem_cons] at h
    simp only [BitEncoding.frames, List.length_append, BitEncoding.frame_length]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

/-- A coordinate's codeword is present in the framed vector, not an assumed size oracle. -/
theorem coordinate_length_le (G : AlgebraicDataField) (x : G.fixedField) (i : Fin G.fieldDimension) :
    (BitEncoding.rat.encode (G.fieldCoordinates x i)).length ≤
      (G.fieldEncoding.encode x).length := by
  have h := mem_length_le_frames (ws := (List.ofFn (G.fieldCoordinates x)).map BitEncoding.rat.encode) (List.mem_map.mpr
    ⟨G.fieldCoordinates x i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩)
  change _ ≤ (BitEncoding.frame (BitEncoding.nat.encode (List.ofFn (G.fieldCoordinates x)).length) ++
    BitEncoding.frames ((List.ofFn (G.fieldCoordinates x)).map BitEncoding.rat.encode)).length
  rw [List.length_append]
  omega

/-- Both reduced numerator and positive denominator are exponentially bounded in actual input bits. -/
theorem coordinate_bounds (G : AlgebraicDataField) (x : G.fixedField) (i : Fin G.fieldDimension) :
    (G.fieldCoordinates x i).num.natAbs ≤ 2 ^ (G.fieldEncoding.encode x).length ∧
    (G.fieldCoordinates x i).den ≤ 2 ^ (G.fieldEncoding.encode x).length := by
  have h := rat_bounds (G.fieldCoordinates x i)
  have hm := Nat.pow_le_pow_right (n := 2) (by omega) (coordinate_length_le G x i)
  exact ⟨h.1.trans hm, h.2.trans hm⟩

/-- The product of the actual reduced denominators clears all coordinates. -/
def certificate (G : AlgebraicDataField) (x : G.fixedField) : Certificate G.fieldBasis x where
  denominator := ∏ i, (G.fieldCoordinates x i).den
  denominator_pos := Finset.prod_pos (fun i _ => (G.fieldCoordinates x i).den_pos)
  numerator := fun i => (G.fieldCoordinates x i).num *
    ((∏ j, (G.fieldCoordinates x j).den) / (G.fieldCoordinates x i).den : ℕ)
  spec := by
    intro i
    have hd : (G.fieldCoordinates x i).den ∣ ∏ j, (G.fieldCoordinates x j).den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have he := Nat.mul_div_cancel' hd
    have hcast : ((∏ j, (G.fieldCoordinates x j).den : ℕ) : ℚ) =
        (((∏ j, (G.fieldCoordinates x j).den) / (G.fieldCoordinates x i).den : ℕ) : ℚ) *
        ((G.fieldCoordinates x i).den : ℚ) := by
      exact_mod_cast (by simpa only [Nat.mul_comm] using he.symm)
    change ((∏ j, (G.fieldCoordinates x j).den : ℕ) : ℚ) * G.fieldCoordinates x i = _
    rw [hcast, mul_assoc, Rat.den_mul_eq_num]
    simp only [Int.cast_mul, Int.cast_natCast]
    ring

theorem certificate_den_bound (G : AlgebraicDataField) (x : G.fixedField) :
    (certificate G x).denominator ≤ 2 ^ (G.fieldDimension * (G.fieldEncoding.encode x).length) := by
  calc
    _ ≤ ∏ _i : Fin G.fieldDimension, 2 ^ (G.fieldEncoding.encode x).length :=
      Finset.prod_le_prod (fun i _ => (coordinate_bounds G x i).2)
    _ = _ := by simp [← pow_mul, Nat.mul_comm]

theorem certificate_num_bound (G : AlgebraicDataField) (x : G.fixedField) (i : Fin G.fieldDimension) :
    ((certificate G x).numerator i).natAbs ≤
      2 ^ ((G.fieldDimension + 1) * (G.fieldEncoding.encode x).length) := by
  have hd := certificate_den_bound G x
  change ((G.fieldCoordinates x i).num *
    ((certificate G x).denominator / (G.fieldCoordinates x i).den : ℕ)).natAbs ≤ _
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  calc
    _ ≤ 2 ^ (G.fieldEncoding.encode x).length *
        2 ^ (G.fieldDimension * (G.fieldEncoding.encode x).length) :=
      Nat.mul_le_mul (coordinate_bounds G x i).1 ((Nat.div_le_self _ _).trans hd)
    _ = _ := by rw [← pow_add]; congr 1; ring

/-- Archimedean coordinate magnitude bound, with no denominator-height premise. -/
theorem coordinate_abs_bound (G : AlgebraicDataField) (x : G.fixedField) (i : Fin G.fieldDimension) :
    |(G.fieldCoordinates x i : ℝ)| ≤ (2 : ℝ) ^ (G.fieldEncoding.encode x).length := by
  have hd : (1 : ℝ) ≤ (G.fieldCoordinates x i).den := by
    exact_mod_cast (G.fieldCoordinates x i).den_pos
  have hn : |((G.fieldCoordinates x i).num : ℝ)| ≤
      (2 : ℝ) ^ (G.fieldEncoding.encode x).length := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast (coordinate_bounds G x i).1
  rw [Rat.cast_def, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (G.fieldCoordinates x i).den)]
  exact (div_le_self (abs_nonneg _) hd).trans hn

/-- A fixed exponential in actual input length, with its constant chosen once. -/
def ExpBound {α : Type*} (size : α → ℕ) (f : α → ℝ) : Prop :=
  ∃ C : ℕ, ∀ x, f x ≤ (2 : ℝ) ^ (C * (size x + 1))

namespace ExpBound
variable {α : Type*} {size : α → ℕ} {f g : α → ℝ}

theorem mono (hg : ExpBound size g) (h : ∀ x, f x ≤ g x) : ExpBound size f := by
  obtain ⟨C, hC⟩ := hg
  exact ⟨C, fun x => (h x).trans (hC x)⟩

theorem const (size : α → ℕ) (a : ℝ) : ExpBound size (fun _ => a) := by
  obtain ⟨n, hn⟩ := exists_nat_gt a
  refine ⟨n, fun x => hn.le.trans ?_⟩
  have h : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  exact h.trans (pow_le_pow_right₀ (by norm_num) (by simpa using Nat.mul_le_mul_left n (show 1 ≤ size x + 1 by omega)))

theorem power (size : α → ℕ) (c : ℕ) :
    ExpBound size (fun x => (2 : ℝ) ^ (c * size x)) := by
  exact ⟨c, fun x => pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left c (by omega))⟩

theorem add (hf : ExpBound size f) (hg : ExpBound size g) :
    ExpBound size (fun x => f x + g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun x => ?_⟩
  have hfa := (ha x).trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (Nat.mul_le_mul_right (size x + 1) (Nat.le_add_right a b)))
  have hgb := (hb x).trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (Nat.mul_le_mul_right (size x + 1) (Nat.le_add_left b a)))
  calc
    f x + g x ≤ (2 : ℝ) ^ ((a+b)*(size x+1)) * 2 := by linarith
    _ = 2 ^ ((a+b)*(size x+1)+1) := by rw [pow_succ]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by nlinarith)

theorem mul (hf : ExpBound size f) (hg : ExpBound size g) (hg0 : ∀ x, 0 ≤ g x) :
    ExpBound size (fun x => f x * g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, fun x => ?_⟩
  calc
    _ ≤ (2 : ℝ) ^ (a * (size x + 1)) * 2 ^ (b * (size x + 1)) :=
      mul_le_mul (ha x) (hb x) (hg0 x) (by positivity)
    _ = _ := by rw [← pow_add, Nat.add_mul]

theorem pow (hf : ExpBound size f) (hf0 : ∀ x, 0 ≤ f x) (k : ℕ) :
    ExpBound size (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using const size 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf hf0

end ExpBound

/-- The fixed sum of root-isolating interval widths. -/
def widthSum (G : AlgebraicDataField) : ℝ :=
  (∑ i, (((DataFieldApproximation.basisRealCertificate G i).upper -
    (DataFieldApproximation.basisRealCertificate G i).lower : ℚ) : ℝ)) +
  (∑ i, (((DataFieldApproximation.basisImagCertificate G i).upper -
    (DataFieldApproximation.basisImagCertificate G i).lower : ℚ) : ℝ))

theorem width_nonneg {a : ℝ} (c : FixedAlgebraicApproximation.RootCertificate a) :
    0 ≤ ((c.upper - c.lower : ℚ) : ℝ) := by
  push_cast
  linarith [c.lower_lt, c.lt_upper]

theorem errorWeight_nonneg (G : AlgebraicDataField) (x : G.fixedField) :
    0 ≤ DataFieldApproximation.errorWeight G x := by
  apply add_nonneg <;> apply Finset.sum_nonneg <;> intro i _ <;>
    exact mul_nonneg (abs_nonneg _) (width_nonneg _)

theorem errorWeight_bound (G : AlgebraicDataField) (x : G.fixedField) :
    DataFieldApproximation.errorWeight G x ≤
      (2 : ℝ) ^ (G.fieldEncoding.encode x).length * widthSum G := by
  unfold DataFieldApproximation.errorWeight widthSum
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  apply add_le_add <;> apply Finset.sum_le_sum <;> intro i _ <;>
    exact mul_le_mul_of_nonneg_right (coordinate_abs_bound G x i) (width_nonneg _)

theorem norm_expBound (G : AlgebraicDataField) :
    ExpBound (fun x => (G.fieldEncoding.encode x).length) (fun x => ‖(x : ℂ)‖) := by
  have hb : 0 ≤ G.basisNormSum := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  exact ((ExpBound.power _ 1).mul (ExpBound.const _ G.basisNormSum) (fun _ => hb)).mono
    (fun x => by simpa only [Nat.one_mul] using G.norm_le_coordinates x _ (coordinate_abs_bound G x))

theorem errorWeight_expBound (G : AlgebraicDataField) :
    ExpBound (fun x => (G.fieldEncoding.encode x).length)
      (DataFieldApproximation.errorWeight G) := by
  have hw : 0 ≤ widthSum G := by
    apply add_nonneg <;> apply Finset.sum_nonneg <;> intro i _ <;> exact width_nonneg _
  exact ((ExpBound.power _ 1).mul (ExpBound.const _ (widthSum G)) (fun _ => hw)).mono
    (fun x => by simpa only [Nat.one_mul] using errorWeight_bound G x)

/-- The explicit separation polynomial evaluated at the proven encoding heights. -/
def inverseMajorant (G : AlgebraicDataField) (x : G.fixedField) : ℝ :=
  (G.fieldDimension.factorial : ℝ) *
    (((G.fieldDimension : ℝ) * (2 : ℝ) ^ ((G.fieldDimension + 1) *
        (G.fieldEncoding.encode x).length) +
      (2 : ℝ) ^ (G.fieldDimension * (G.fieldEncoding.encode x).length)) *
        (G.structureBound : ℝ)) ^ G.fieldDimension * G.basisNormSum

theorem inverse_norm_le_majorant (G : AlgebraicDataField) (x : G.fixedField) :
    ‖((x⁻¹ : G.fixedField) : ℂ)‖ ≤ inverseMajorant G x := by
  have hb : 0 ≤ G.basisNormSum := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  by_cases hx : x = 0
  · simp only [hx, inv_zero, ZeroMemClass.coe_zero, _root_.norm_zero]
    unfold inverseMajorant
    positivity
  · have h := G.inverse_norm_bound_of_certificate (certificate G x) hx
      (2 ^ ((G.fieldDimension + 1) * (G.fieldEncoding.encode x).length))
      (certificate_num_bound G x)
    have hden : ((certificate G x).denominator : ℝ) ≤
        (2 : ℝ) ^ (G.fieldDimension * (G.fieldEncoding.encode x).length) := by
      exact_mod_cast certificate_den_bound G x
    push_cast at h
    refine h.trans ?_
    unfold inverseMajorant
    apply mul_le_mul_of_nonneg_right _ hb
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hden) (by positivity)

theorem inverse_norm_expBound (G : AlgebraicDataField) :
    ExpBound (fun x => (G.fieldEncoding.encode x).length)
      (fun x => ‖((x⁻¹ : G.fixedField) : ℂ)‖) := by
  let size : G.fixedField → ℕ := fun x => (G.fieldEncoding.encode x).length
  have h₁ := (ExpBound.const size (G.fieldDimension : ℝ)).mul
    (ExpBound.power size (G.fieldDimension + 1)) (fun x => by positivity)
  have h₂ := (h₁.add (ExpBound.power size G.fieldDimension)).mul
    (ExpBound.const size (G.structureBound : ℝ)) (fun x => by positivity)
  have h₃ := h₂.pow (fun x => by positivity) G.fieldDimension
  have h₄ := (ExpBound.const size (G.fieldDimension.factorial : ℝ)).mul h₃
    (fun x => by positivity)
  have hb : 0 ≤ G.basisNormSum := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  exact (h₄.mul (ExpBound.const size G.basisNormSum) (fun _ => hb)).mono
    (inverse_norm_le_majorant G)

/-- The complete absolute-error envelope grows at most exponentially in input bits. -/
theorem errorEnvelope_expBound (G : AlgebraicDataField) :
    ExpBound (fun x => (G.fieldEncoding.encode x).length)
      (DataFieldModulusMachine.errorEnvelope G) := by
  have hsum := (norm_expBound G).add (errorWeight_expBound G)
  have hsq := hsum.pow (fun x => add_nonneg (norm_nonneg _) (errorWeight_nonneg G x)) 2
  exact ((errorWeight_expBound G).add (ExpBound.const _ 1)).add hsq

/-- A fixed linear precision overhead suffices for relative modulus approximation.
All size premises have been discharged from the canonical field encoding. -/
theorem exists_errorEnvelope_inverse_bound (G : AlgebraicDataField) :
    ∃ C : ℕ, ∀ x : G.fixedField, x ≠ 0 →
      DataFieldModulusMachine.errorEnvelope G x * ‖((x⁻¹ : G.fixedField) : ℂ)‖ ≤
        (2 : ℝ) ^ (C * ((G.fieldEncoding.encode x).length + 1)) := by
  obtain ⟨C, hC⟩ := (errorEnvelope_expBound G).mul (inverse_norm_expBound G)
    (fun x => norm_nonneg _)
  exact ⟨C, fun x _ => hC x⟩

end DataFieldEncodingHeight
end AmplitudeNorm
