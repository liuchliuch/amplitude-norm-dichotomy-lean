import AmplitudeNorm.DualRailCertificate
import AmplitudeNorm.AlgebraicVectorNorm
import AmplitudeNorm.SelectedSectorWords

/-! Fixed six-rail resource vectors for the three primitive arity shapes.
The constructions below are vectors, not assumed physical preparation gates. -/
noncomputable section
namespace AmplitudeNorm.DualRailResource
open scoped BigOperators

inductive Shape where
  | unary | copy | binary
  deriving DecidableEq

abbrev Shape.inputs : Shape → ℕ | .unary => 1 | .copy => 1 | .binary => 2
abbrev Shape.outputs : Shape → ℕ | .unary => 1 | .copy => 2 | .binary => 1
abbrev Logical (s : Shape) := Bits s.outputs × Bits s.inputs
abbrev Operator (s : Shape) := Matrix (Bits s.outputs) (Bits s.inputs) ℂ

def basisWord (s : Shape) : Logical s → Bits 6 :=
  match s with
  | .unary => fun z => ![z.1 0, !z.1 0, !z.2 0, z.2 0, false, true]
  | .copy => fun z => ![z.1 0, !z.1 0, z.1 1, !z.1 1, !z.2 0, z.2 0]
  | .binary => fun z => ![z.1 0, !z.1 0, !z.2 0, z.2 0, !z.2 1, z.2 1]

theorem basisWord_injective (s : Shape) : Function.Injective (basisWord s) := by
  intro a b h
  apply Prod.ext
  · funext i
    cases s <;> fin_cases i
    all_goals first
      | exact congrFun h 0
      | exact congrFun h 2
  · funext i
    cases s <;> fin_cases i
    all_goals first
      | exact congrFun h 3
      | exact congrFun h 5

theorem basisWord_weight (s : Shape) (z : Logical s) :
    SelectedSectorWords.weight (basisWord s z) = 3 := by
  cases s
  · rcases z with ⟨y,x⟩
    cases hy : y 0 <;> cases hx : x 0 <;>
      simp only [SelectedSectorWords.weight, Fin.sum_univ_succ]
    all_goals simp [basisWord, hy, hx]
  · rcases z with ⟨y,x⟩
    cases hy : y 0 <;> cases hz : y 1 <;> cases hx : x 0 <;>
      simp only [SelectedSectorWords.weight, Fin.sum_univ_succ]
    all_goals simp [basisWord, hy, hz, hx]
  · rcases z with ⟨y,x⟩
    cases hy : y 0 <;> cases hx : x 0 <;> cases hz : x 1 <;>
      simp only [SelectedSectorWords.weight, Fin.sum_univ_succ]
    all_goals simp [basisWord, hy, hx, hz]

def raw (s : Shape) (M : Operator s) (w : Bits 6) : ℂ :=
  ∑ z : Logical s, if w = basisWord s z then M z.1 z.2 else 0

@[simp] theorem raw_on_basis (s : Shape) (M : Operator s) (z : Logical s) :
    raw s M (basisWord s z) = M z.1 z.2 := by
  classical
  simp [raw, (basisWord_injective s).eq_iff]

theorem raw_off_basis (s : Shape) (M : Operator s) (w : Bits 6)
    (hw : w ∉ Set.range (basisWord s)) : raw s M w = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro z hz
  exact ite_eq_right (fun h => hw ⟨z,h.symm⟩)

theorem raw_support (s : Shape) (M : Operator s) (w : Bits 6)
    (hw : raw s M w ≠ 0) : SelectedSectorWords.weight w = 3 := by
  by_cases h : w ∈ Set.range (basisWord s)
  · obtain ⟨z,rfl⟩ := h
    exact basisWord_weight s z
  · exact (hw (raw_off_basis s M w h)).elim

theorem raw_ne_zero (s : Shape) (M : Operator s) (hM : M ≠ 0) : raw s M ≠ 0 := by
  intro h
  apply hM
  ext y x
  have hh := congrFun h (basisWord s (y,x))
  simpa using hh

def frobenius (s : Shape) (M : Operator s) : ℝ :=
  ‖(WithLp.toLp 2 (fun z : Logical s => M z.1 z.2) : EuclideanSpace ℂ (Logical s))‖

theorem raw_norm (s : Shape) (M : Operator s) :
    ‖(WithLp.toLp 2 (raw s M) : EuclideanSpace ℂ (Bits 6))‖ = frobenius s M := by
  classical
  have hs : ∑ w : Bits 6, ‖raw s M w‖ ^ 2 = ∑ z : Logical s, ‖M z.1 z.2‖ ^ 2 := by
    calc
      _ = ∑ w ∈ Finset.univ.image (basisWord s), ‖raw s M w‖ ^ 2 := by
        apply (Finset.sum_subset (Finset.subset_univ _ ) ?_).symm
        intro w hw hnot
        have hn : w ∉ Set.range (basisWord s) := by simpa using hnot
        rw [raw_off_basis s M w hn, norm_zero, zero_pow (by omega)]
      _ = ∑ z : Logical s, ‖raw s M (basisWord s z)‖ ^ 2 :=
        Finset.sum_image (fun a _ b _ h => basisWord_injective s h)
      _ = _ := by simp only [raw_on_basis]
  have hh : ‖(WithLp.toLp 2 (raw s M) : EuclideanSpace ℂ (Bits 6))‖ ^ 2 =
      (frobenius s M) ^ 2 := by
    simpa only [frobenius, PiLp.norm_sq_eq_of_L2] using hs
  have hn : 0 ≤ frobenius s M := norm_nonneg _
  nlinarith [norm_nonneg (WithLp.toLp 2 (raw s M) : EuclideanSpace ℂ (Bits 6))]

theorem frobenius_ne_zero (s : Shape) (M : Operator s) (hM : M ≠ 0) : frobenius s M ≠ 0 := by
  rw [← raw_norm]
  apply norm_ne_zero_iff.mpr
  intro h
  apply raw_ne_zero s M hM
  exact congrArg WithLp.ofLp h

def target (s : Shape) (M : Operator s) (w : Bits 6) : ℂ :=
  raw s M w / (frobenius s M : ℂ)

theorem target_normalized (s : Shape) (M : Operator s) (hM : M ≠ 0) :
    ‖(WithLp.toLp 2 (target s M) : EuclideanSpace ℂ (Bits 6))‖ = 1 := by
  have he : target s M = AlgebraicVectorNorm.normalized (raw s M) := by
    funext w
    simp only [target, AlgebraicVectorNorm.normalized, raw_norm]
  rw [he]
  exact AlgebraicVectorNorm.normalized_norm _ (raw_ne_zero s M hM)

theorem raw_algebraic (s : Shape) (M : Operator s)
    (hM : ∀ y x, IsAlgebraic ℚ (M y x)) (w : Bits 6) : IsAlgebraic ℚ (raw s M w) := by
  apply CliffordAlgebraic.algebraic_sum
  intro z hz
  split_ifs
  · exact hM _ _
  · exact isAlgebraic_zero

theorem frobenius_algebraic (s : Shape) (M : Operator s)
    (hM : ∀ y x, IsAlgebraic ℚ (M y x)) : IsAlgebraic ℚ (frobenius s M : ℂ) :=
  AlgebraicVectorNorm.euclidean_norm_algebraic _ (fun z => hM z.1 z.2)

theorem target_algebraic (s : Shape) (M : Operator s)
    (hM : ∀ y x, IsAlgebraic ℚ (M y x)) (w : Bits 6) : IsAlgebraic ℚ (target s M w) :=
  CliffordAlgebraic.algebraic_div (raw_algebraic s M hM w) (frobenius_algebraic s M hM)

theorem target_support (s : Shape) (M : Operator s) (w : Bits 6)
    (hw : target s M w ≠ 0) : SelectedSectorWords.weight w = 3 := by
  apply raw_support s M w
  intro h
  exact hw (by simp [target,h])

theorem target_real (s : Shape) (M : Operator s) (hM : ∀ y x, (M y x).im = 0)
    (w : Bits 6) : (target s M w).im = 0 := by
  have hr : (raw s M w).im = 0 := by
    simp only [raw, Complex.im_sum]
    apply Finset.sum_eq_zero
    intro z hz
    split_ifs
    · exact hM _ _
    · rfl
  simp [target, Complex.div_im, hr]

def kappa (s : Shape) (M : Operator s) (c d : ℂ) : ℂ :=
  (c*d)^s.inputs / (frobenius s M : ℂ)

theorem kappa_ne_zero (s : Shape) (M : Operator s) (hM : M ≠ 0)
    (c d : ℂ) (hcd : c*d ≠ 0) : kappa s M c d ≠ 0 := by
  exact div_ne_zero (pow_ne_zero _ hcd) (Complex.ofReal_ne_zero.mpr (frobenius_ne_zero s M hM))

theorem kappa_algebraic (s : Shape) (M : Operator s)
    (hM : ∀ y x, IsAlgebraic ℚ (M y x)) (c d : ℂ)
    (hc : IsAlgebraic ℚ c) (hd : IsAlgebraic ℚ d) : IsAlgebraic ℚ (kappa s M c d) :=
  CliffordAlgebraic.algebraic_div ((hc.mul hd).pow _) (frobenius_algebraic s M hM)

end AmplitudeNorm.DualRailResource
