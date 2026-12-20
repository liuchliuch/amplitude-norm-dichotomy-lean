import AmplitudeNorm.CountingHadamardLayer

/-! Actual Hadamard sandwiches of a clean, optionally phased, reversible
reference circuit. The clean basis-action premise is explicit; this is not
an assumed reversible compiler or a counting-hardness theorem. -/
noncomputable section
namespace AmplitudeNorm.CountingSandwich
open CountingReferenceGates CountingHadamardLayer CircuitTensor CircuitUnitarity

 theorem mul_layer_zero_column {n w : ℕ} (ports : Fin n ↪ Fin w) (A : QMatrix w)
    (x y : Bits w) (hx : x ∘ ports = (fun _ => false)) :
    (A * (embed ports (layer n)).eval) y x =
      hscale ^ n * ∑ z : Bits n, A y (fillPorts ports x z) := by
  classical
  rw [embed_eval, Matrix.mul_apply, ← sum_selected_bits ports x
    (fun z => A y (fillPorts ports x z))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : SameOutside ports u x
  · simp only [liftMatrix, ite_eq_left hu, hx]
    rw [fill_recover ports x u hu]
    change A y u * (layer n).amplitude (fun _ => false) (u ∘ ports) = _
    rw [layer_zero_column]
    ring
  · simp [liftMatrix, hu]

 def sandwich {n w : ℕ} (ports : Fin n ↪ Fin w) (C : Circuit library w) :
    Circuit library w := embed ports (layer n) ++ C ++ embed ports (layer n)

@[simp] theorem sandwich_length {n w : ℕ} (ports : Fin n ↪ Fin w)
    (C : Circuit library w) : (sandwich ports C).length = C.length + 2*n := by
  simp [sandwich]
  omega

/-- Literal complete-endpoint amplitude, not a marginal or partial trace.
The middle circuit is an actual native circuit whose basis action is proved
separately. All surrounding operations are native H placements. -/
theorem sandwich_amplitude {n w : ℕ} (ports : Fin n ↪ Fin w)
    (C : Circuit library w) (initial final : Bits w)
    (hi : initial ∘ ports = (fun _ => false))
    (hf : final ∘ ports = (fun _ => false))
    (output : Bits n → Bits w) (weight : Bits n → ℂ)
    (hC : ∀ z r, C.eval r (fillPorts ports initial z) =
      if r = output z then weight z else 0) :
    (sandwich ports C).amplitude initial final =
      (1 / 2 : ℂ)^n * ∑ z : Bits n,
        if SameOutside ports final (output z) then weight z else 0 := by
  classical
  unfold Circuit.amplitude sandwich
  rw [Circuit.eval_append, Circuit.eval_append, ← Matrix.mul_assoc,
    mul_layer_zero_column ports _ initial final hi]
  have hm (z : Bits n) :
      ((embed ports (layer n)).eval * C.eval) final (fillPorts ports initial z) =
        (if SameOutside ports final (output z) then hscale ^ n else 0) * weight z := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (output z)]
    · rw [hC z, ite_eq_left rfl, embed_eval]
      unfold liftMatrix
      split_ifs with ho
      · change (layer n).amplitude (output z ∘ ports) (final ∘ ports) * weight z = _
        rw [hf, layer_zero_row]
      · rfl
    · intro r _ hr
      rw [hC z, ite_eq_right hr]
      simp
    · simp
  simp_rw [hm]
  calc
    _ = (hscale ^ n * hscale ^ n) * ∑ z : Bits n,
        if SameOutside ports final (output z) then weight z else 0 := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> ring
    _ = _ := by rw [hscale_pow_twice]

end AmplitudeNorm.CountingSandwich
