import AmplitudeNorm.FilteredCircuitProbabilities
import AmplitudeNorm.OddResourceInverse

namespace AmplitudeNorm.PhysicalRatioGroup
open FilteredCircuitProbabilities OddResourceInverse

/-- The identity circuit witnesses the unit ratio. -/
theorem one_actual (G : Library) : PositiveUnaryRatio G 1 := by
  refine ⟨GadgetNetwork.identity G 1, 1, 1, 1, one_ne_zero, zero_lt_one, zero_lt_one, ?_, ?_⟩
  · simp [GadgetNetwork.identity_matrix, Matrix.diagonal_one]
  · simp

/-- Serial composition multiplies actual positive ratios and retains both scales. -/
theorem mul_actual {G : Library} {u v : ℝˣ}
    (hu : PositiveUnaryRatio G u) (hv : PositiveUnaryRatio G v) :
    PositiveUnaryRatio G (u*v) := by
  obtain ⟨T, c, a, b, hc, ha, hb, hT, hu⟩ := hu
  obtain ⟨U, d, e, f, hd, he, hf, hU, hv⟩ := hv
  refine ⟨GadgetComposition.compose T U, d*c, a*e, b*f, mul_ne_zero hd hc,
    mul_pos ha he, mul_pos hb hf, ?_, ?_⟩
  · rw [GadgetComposition.compose_matrix, hT, hU, ← Matrix.diagonal_smul,
      ← Matrix.diagonal_smul, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext x
    cases hx : x 0 <;> simp [smul_eq_mul, hx] <;> ring
  · simp only [Units.val_mul, hu, hv]
    exact div_mul_div_comm a b e f

/-- Odd resources physically exchange the positive diagonal entries. The resulting
ratio is the reciprocal, while the original complex scalar is retained once. -/
theorem inv_actual {G : Library} (cup : Gadget G 0 2) (cap : Gadget G 2 0)
    (a b c d : ℂ)
    (hcup : ∀ y x, cup.matrix y x = odd a b y)
    (hcap : ∀ y x, cap.matrix y x = odd c d x)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    {u : ℝˣ} (hu : PositiveUnaryRatio G u) : PositiveUnaryRatio G u⁻¹ := by
  obtain ⟨T, z, e, f, hz, he, hf, hT, hu⟩ := hu
  have hdiag : T.matrix = Matrix.diagonal
      (fun x : Bits 1 => if x 0 then z*(f : ℂ) else z*(e : ℂ)) := by
    rw [hT, ← Matrix.diagonal_smul]
    congr 1
    funext x
    cases hx : x 0 <;> simp [smul_eq_mul, hx]
  refine ⟨inverseGadget cup cap T, a*b*c*d*z, f, e,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd) hz,
    hf, he, ?_, ?_⟩
  · rw [inverseGadget_matrix cup cap T a b c d (z*(e : ℂ)) (z*(f : ℂ)) hcup hcap hdiag,
      ← Matrix.diagonal_smul, ← Matrix.diagonal_smul]
    congr 1
    funext x
    cases hx : x 0 <;> simp [smul_eq_mul, hx] <;> ring
  · simp [hu, inv_div]

/-- Under explicit actual odd resources, actual ratios themselves form a subgroup. -/
def actualSubgroup {G : Library} (cup : Gadget G 0 2) (cap : Gadget G 2 0)
    (a b c d : ℂ)
    (hcup : ∀ y x, cup.matrix y x = odd a b y)
    (hcap : ∀ y x, cap.matrix y x = odd c d x)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) : Subgroup ℝˣ where
  carrier := {u | PositiveUnaryRatio G u}
  one_mem' := one_actual G
  mul_mem' := mul_actual
  inv_mem' := inv_actual cup cap a b c d hcup hcap ha hb hc hd

/-- No generated element is declared physical by definition: closure membership is
eliminated using the proved physical multiplication and inverse constructions. -/
theorem mem_positiveRatioGroup_iff {G : Library} (cup : Gadget G 0 2) (cap : Gadget G 2 0)
    (a b c d : ℂ)
    (hcup : ∀ y x, cup.matrix y x = odd a b y)
    (hcap : ∀ y x, cap.matrix y x = odd c d x)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (u : ℝˣ) :
    u ∈ positiveRatioGroup G ↔ PositiveUnaryRatio G u := by
  constructor
  · intro hu
    have hle : Subgroup.closure {u | PositiveUnaryRatio G u} ≤
        actualSubgroup cup cap a b c d hcup hcap ha hb hc hd :=
      (Subgroup.closure_le _).mpr (fun _ h => h)
    exact hle hu
  · intro hu
    exact Subgroup.subset_closure hu

/-- Exact equality of the generated group's carrier and witnessed actual ratios. -/
theorem positiveRatioGroup_carrier {G : Library} (cup : Gadget G 0 2) (cap : Gadget G 2 0)
    (a b c d : ℂ)
    (hcup : ∀ y x, cup.matrix y x = odd a b y)
    (hcap : ∀ y x, cap.matrix y x = odd c d x)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (positiveRatioGroup G : Set ℝˣ) = {u | PositiveUnaryRatio G u} := by
  ext u
  exact mem_positiveRatioGroup_iff cup cap a b c d hcup hcap ha hb hc hd u

end AmplitudeNorm.PhysicalRatioGroup
