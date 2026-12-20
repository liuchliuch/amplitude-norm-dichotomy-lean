import AmplitudeNorm.Marginal

/-!
# Correctness of the routed adjoint circuit

The first block can produce any intermediate string z. The unused wires of the
adjoint circuit impose precisely the measured bits of z. The two matrix entries
for every surviving string are complex conjugates.
-/
namespace AmplitudeNorm.Marginal
open CircuitTensor CircuitUnitarity RelationalOracle

private theorem join_route {n : ℕ} (S : List ℕ) (x y : Bits n) :
    join x y ∘ route n S = mix S x y := by
  funext j
  change join x y (if j.val ∈ S then right n n j else left n n j) = _
  by_cases hj : j.val ∈ S
  · rw [ite_eq_left hj]
    exact (congrFun (join_right x y) j).trans (ite_eq_left hj).symm
  · rw [ite_eq_right hj]
    exact (congrFun (join_left x y) j).trans (ite_eq_right hj).symm

private theorem outside_route {n : ℕ} (S : List ℕ) (x y z : Bits n) :
    SameOutside (route n S) (join (mix S x y) (mix S y x)) (join z y) ↔
      ∀ j : Fin n, j.val ∈ S → z j = y j := by
  constructor
  · intro h j hj
    have idle : left n n j ∉ Set.range (route n S) := by
      rintro ⟨k, hk⟩
      change (if k.val ∈ S then right n n k else left n n k) = left n n j at hk
      by_cases hkS : k.val ∈ S
      · have he : right n n k = left n n j := by simpa only [hkS, ↓reduceIte] using hk
        exact Set.disjoint_left.mp (left_right_disjoint n n) ⟨j, rfl⟩ ⟨k, he⟩
      · have he : left n n k = left n n j := by simpa only [hkS, ↓reduceIte] using hk
        exact hkS ((left n n).injective he ▸ hj)
    simpa [left, join, mix, hj] using (h _ idle).symm
  · intro h i
    refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) i
    · have hjS : j.val ∈ S := by
        by_contra hn
        exact hj ⟨j, by simp [route, left, hn]⟩
      simp [join, mix, hjS, h j hjS]
    · have hjS : j.val ∉ S := by
        intro hin
        exact hj ⟨j, by simp [route, right, hin]⟩
      change (join (mix S x y) (mix S y x) ∘ right n n) j = (join z y ∘ right n n) j
      rw [join_right, join_right]
      exact ite_eq_right hjS

private theorem sum_on_left {n : ℕ} (A : QMatrix (n+n)) (U : QMatrix n)
    (b : Bits (n+n)) (x y : Bits n) :
    (A * liftMatrix (left n n) U) b (join x y) =
      ∑ z : Bits n, A b (join z y) * U z x := by
  rw [Matrix.mul_apply, ← sum_selected_bits (left n n) (join x y)
    (fun z => A b (join z y) * U z x)]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : SameOutside (left n n) w (join x y)
  · have hr : w ∘ right n n = y := (outside_left w (join x y)).mp h |>.trans (join_right x y)
    have hw : join (w ∘ left n n) y = w := by rw [← hr, join_split]
    simp only [liftMatrix, ite_eq_left h, join_left, hw]
  · simp [liftMatrix, h]

/-- An exact marginal equals one complete amplitude over the adjoint library. -/
theorem query_amplitude {G : Library} (i : Instance G) (S : List ℕ) :
    (query i S).amplitude = (probability i S : ℂ) := by
  simp only [query, Instance.amplitude, Circuit.amplitude, Circuit.eval_append,
    embed_eval, DaggerLibrary.daggerCircuit_eval, DaggerLibrary.embedCircuit_eval,
    sum_on_left, probability, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro z _
  have hout : mix S (mix S i.input i.output) (mix S i.output i.input) = i.input := by
    funext j
    by_cases hj : j.val ∈ S <;> simp [mix, hj]
  by_cases hz : ∀ j : Fin i.width, j.val ∈ S → z j = i.output j
  · have hin : mix S z i.output = z := by
      funext j
      by_cases hj : j.val ∈ S
      · simp [mix, hj, hz j hj]
      · simp [mix, hj]
    simp only [liftMatrix, outside_route, ite_eq_left hz, join_route, hout, hin,
      Matrix.conjTranspose_apply, ← Complex.normSq_eq_norm_sq]
    exact Complex.normSq_eq_conj_mul_self.symm
  · simp [liftMatrix, outside_route, hz]

end AmplitudeNorm.Marginal
