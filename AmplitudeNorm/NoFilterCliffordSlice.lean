import AmplitudeNorm.NoFilterPauli
import AmplitudeNorm.CompactUnaryTwoByTwo

/-!
# Full-rank unary slices of Clifford matrices

A row with two nonzero entries in a two-by-two slice gives a sign
relation between its two determinant terms. Full rank forces opposite signs.
When each row has at most one nonzero entry, full rank makes the slice
monomial. In both cases the common modulus gives a scalar Gram matrix.
-/

namespace AmplitudeNorm.NoFilter
open CompactUnary

private theorem scalar_of_flat_rectangle (M : QMatrix 1)
    (flat : ∀ y x z w, M y x ≠ 0 → M z w ≠ 0 → ‖M y x‖ = ‖M z w‖)
    (rect : ∀ y x z w, M y x ≠ 0 → M y w ≠ 0 →
      M y x * M z w = M y w * M z x ∨ M y x * M z w = -(M y w * M z x))
    (hd : M.det ≠ 0) : IsScalarUnitary M := by
  let u : Bits 1 := fun _ => false
  let v : Bits 1 := fun _ => true
  let a := M u u
  let b := M u v
  let c := M v u
  let d := M v v
  rw [unary_det, sub_ne_zero] at hd
  change a * d ≠ b * c at hd
  have mass : ∀ y x z w, M y x ≠ 0 → M z w ≠ 0 →
      star (M y x) * M y x = star (M z w) * M z w := by
    intro y x z w hy hz
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, flat y x z w hy hz]
  have gram : star a * a + star c * c = star b * b + star d * d ∧
      star a * b + star c * d = 0 := by
    by_cases h : a * d = -(b * c)
    · have had : a * d ≠ 0 := by
        intro he
        apply hd
        rw [he, eq_comm, ← neg_eq_zero, ← h, he]
      have hbc : b * c ≠ 0 := fun he => had (by rw [h, he, neg_zero])
      obtain ⟨ha, hD⟩ := mul_ne_zero_iff.mp had
      obtain ⟨hb, hc⟩ := mul_ne_zero_iff.mp hbc
      have h₁ : star a * a = star d * d := mass u u v v ha hD
      have h₂ : star b * b = star c * c := mass u v v u hb hc
      have h₃ : star a * a = star c * c := mass u u v u ha hc
      refine ⟨by rw [h₁, h₂, add_comm], ?_⟩
      apply mul_left_cancel₀ ha
      linear_combination b * h₃ + star c * h
    · have top : a = 0 ∨ b = 0 := by
        by_contra! hf
        exact (rect u u v v hf.1 hf.2).elim hd h
      have bot : c = 0 ∨ d = 0 := by
        by_contra! hf
        have hr : d * a = c * b ∨ d * a = -(c * b) := rect v v u u hf.2 hf.1
        rw [mul_comm d, mul_comm c] at hr
        exact hr.elim hd h
      rcases top with ha | hb <;> rcases bot with hc | hD
      · exact (hd (by rw [ha, hc, zero_mul, mul_zero])).elim
      · have hbc : b * c ≠ 0 := fun he => hd (by rw [ha, zero_mul, he])
        obtain ⟨hb, hc⟩ := mul_ne_zero_iff.mp hbc
        have he : star b * b = star c * c := mass u v v u hb hc
        simpa [ha, hD] using he.symm
      · have had : a * d ≠ 0 := fun he => hd (by rw [hb, zero_mul, he])
        obtain ⟨ha, hD⟩ := mul_ne_zero_iff.mp had
        have he : star a * a = star d * d := mass u u v v ha hD
        simpa [hb, hc] using he
      · exact (hd (by rw [hb, hD, zero_mul, mul_zero])).elim
  obtain ⟨hdiag, hoff⟩ := gram
  have hrev : star b * a + star d * c = 0 := by
    simpa only [star_add, star_mul, star_star, star_zero] using congrArg star hoff
  refine ⟨Complex.normSq a + Complex.normSq c, ?_, ?_⟩
  · by_cases ha : a = 0
    · have hc : c ≠ 0 := fun he => hd (by rw [ha, he, zero_mul, mul_zero])
      exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr hc)
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr ha) (Complex.normSq_nonneg _)
  · ext x y
    rw [Matrix.mul_apply, unary_sum, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
    obtain ⟨i, rfl⟩ := unaryBits.surjective x
    obtain ⟨j, rfl⟩ := unaryBits.surjective y
    cases i <;> cases j <;>
      simp only [Matrix.conjTranspose_apply, Equiv.apply_eq_iff_eq, Bool.false_eq_true,
        Bool.true_eq_false, ite_false, ite_true, mul_zero, mul_one]
    · rfl
    · exact hoff
    · exact hrev
    · exact hdiag.symm

/-- Pinning all but one input and one output of a Clifford unitary gives
a scalar multiple of a unitary whenever the resulting map has full rank. -/
theorem clifford_submatrix {n : ℕ} (U : QMatrix n) (hl : U.conjTranspose * U = 1)
    (hr : U * U.conjTranspose = 1) (hc : IsClifford U) (ip op : Fin 1 ↪ Fin n)
    (a b : Bits n) (M : QMatrix 1)
    (hm : ∀ y x, M y x = U (fillPorts op b y) (fillPorts ip a x))
    (hd : M.det ≠ 0) : IsScalarUnitary M := by
  apply scalar_of_flat_rectangle M _ _ hd
  · intro y x z w
    simp only [hm]
    exact clifford_flat U hl hr hc _ _ _ _
  · intro y x z w
    simp only [hm]
    exact clifford_rectangle U hl hr hc _ _ _ _

end AmplitudeNorm.NoFilter
