import AmplitudeNorm.PowerRelation
import AmplitudeNorm.Probability

/-!
# Existence of bounded answers for growing approximation factors

For any positive gate count the allowed factor is at least two. The total
oracles already constructed at factor two therefore work with the same
polynomial answer bounds. This argument applies to every decodable query
satisfying the promise, including noncanonical encodings.
-/

namespace AmplitudeNorm.Amplification

open RelationalOracle (Word)

private theorem relax_two {ε : ℝ} {m : ℕ} (hε : ε < 1) (hm : 1 ≤ m)
    {x w : ℝ} (hx : 0 ≤ x) (h : x / 2 ≤ w ∧ w ≤ 2 * x) :
    x / factor ε m ≤ w ∧ w ≤ factor ε m * x := by
  have hfac := two_le_factor hε hm
  exact ⟨(div_le_div_of_nonneg_left hx (by norm_num) hfac).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right hfac hx)⟩

/-- A total oracle meeting the growing-factor promise for amplitude magnitudes. -/
theorem exists_admissible_norm (G : Library) (ε : ℝ) (hε : ε < 1) :
    ∃ (p : Polynomial ℕ) (oracle : Word → Word), AdmissibleWithBound G 1 ε p oracle := by
  obtain ⟨p, oracle, ho⟩ := RelationalOracle.exists_admissible G 2 (by norm_num)
  refine ⟨p, oracle, ?_⟩
  intro q i hi hm hpos
  have hne : i.amplitude ≠ 0 := by
    intro hz
    simp [hz] at hpos
  obtain ⟨z, hd, hz⟩ := ho.1 q i hi
  refine ⟨⟨z, hd, hz.1, ?_⟩, ho.2 q i hi⟩
  simpa only [pow_one] using relax_two hε hm (norm_nonneg _) (hz.2 hne)

/-- A total oracle meeting the growing-factor promise for output probabilities. -/
theorem exists_admissible_probability (G : Library) (ε : ℝ) (hε : ε < 1) :
    ∃ (p : Polynomial ℕ) (oracle : Word → Word), AdmissibleWithBound G 2 ε p oracle := by
  obtain ⟨p, oracle, ho⟩ := Probability.exists_admissible G 2 (by norm_num)
  refine ⟨p, oracle, ?_⟩
  intro q i hi hm hpos
  have hne : i.amplitude ≠ 0 := by
    intro hz
    simp [hz] at hpos
  obtain ⟨⟨z, hd, hz⟩, hl⟩ := ho q i hi
  exact ⟨⟨z, hd, hz.1, relax_two hε hm hpos.le (hz.2 hne)⟩, hl⟩

end AmplitudeNorm.Amplification
