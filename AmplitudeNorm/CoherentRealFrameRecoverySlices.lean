import AmplitudeNorm.CoherentRealFrameRecoveryRigidity

/-! Generic output coefficients have a common real phase when every pinned
unary slice does. Zero coefficients are excluded here explicitly; removing that
exception requires the polynomial/density argument upstream. -/
noncomputable section
namespace AmplitudeNorm.CoherentRealFrameRecovery
open Matrix

/-- Reality of ratios along edges propagates through the entire output cube. -/
theorem real_ratios_of_edges : ∀ n : ℕ, ∀ v : Bits n → ℂ,
    (∀ x, v x ≠ 0) →
    (∀ x y, (∃ i : Fin n, ∀ j, j ≠ i → x j = y j) → (v x / v y).im = 0) →
    ∀ x y, (v x / v y).im = 0 := by
  intro n
  induction n with
  | zero =>
    intro v hn he x y
    have hxy : x = y := Subsingleton.elim _ _
    simp [hxy, hn]
  | succ n ih =>
    intro v hn he x y
    let w : Bits n → ℂ := fun z => v (Fin.cons (y 0) z)
    have hw : ∀ a b, (w a / w b).im = 0 := by
      apply ih w (fun a => hn _)
      intro a b hab
      obtain ⟨i,hi⟩ := hab
      apply he
      refine ⟨i.succ, ?_⟩
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · intro _; simp
      · intro hj
        simp only [Fin.cons_succ]
        exact hi k (fun hk => hj (congrArg Fin.succ hk))
    have hhead : (v x / v (Fin.cons (y 0) (Fin.tail x))).im = 0 := by
      apply he
      refine ⟨0, ?_⟩
      intro j hj
      exact Fin.cases (fun h => (h rfl).elim)
        (fun k _ => by simp [Fin.tail]) j hj
    have htail := hw (Fin.tail x) (Fin.tail y)
    have hy : Fin.cons (y 0) (Fin.tail y) = y := Fin.cons_self_tail y
    change (v (Fin.cons (y 0) (Fin.tail x)) / v (Fin.cons (y 0) (Fin.tail y))).im = 0 at htail
    rw [hy] at htail
    have heq : v x / v y = (v x / v (Fin.cons (y 0) (Fin.tail x))) *
        (v (Fin.cons (y 0) (Fin.tail x)) / v y) := by
      field_simp [hn]
    rw [heq, Complex.mul_im, hhead, htail]
    simp

/-- Every nonzero pinned unary slice is enough to synchronize the phases of a
full-support output tensor. No reality of the native matrix is a premise. -/
theorem projectively_real_of_unary_slices {n : ℕ} (v : Bits n → ℂ)
    (hn : ∀ x, v x ≠ 0)
    (hs : ∀ x (i : Fin n), ∃ c : ℂ, c ≠ 0 ∧
      ∀ b : Bool, (c * v (Function.update x i b)).im = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x, (c * v x).im = 0 := by
  classical
  have hedge : ∀ x y, (∃ i : Fin n, ∀ j, j ≠ i → x j = y j) →
      (v x / v y).im = 0 := by
    intro x y hxy
    obtain ⟨i,hi⟩ := hxy
    obtain ⟨c,hc,hr⟩ := hs x i
    have hy : Function.update x i (y i) = y := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Function.update_of_ne hj, hi j hj]
    have hx : Function.update x i (x i) = x := Function.update_eq_self i x
    have hxreal := hr (x i)
    have hyreal := hr (y i)
    rw [hx] at hxreal
    rw [hy] at hyreal
    have heq : v x / v y = (c * v x) / (c * v y) := by field_simp
    rw [heq, Complex.div_im, hxreal, hyreal]
    simp
  let y : Bits n := fun _ => false
  refine ⟨(v y)⁻¹, inv_ne_zero (hn y), ?_⟩
  intro x
  simpa [div_eq_mul_inv, mul_comm] using real_ratios_of_edges n v hn hedge x y

end AmplitudeNorm.CoherentRealFrameRecovery
