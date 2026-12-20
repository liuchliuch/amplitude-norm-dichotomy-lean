import AmplitudeNorm.CoherentMeasurementRecoveryCircuitInversion

noncomputable section
namespace AmplitudeNorm.CoherentMeasurementRecovery
open CoherentControl ProjectiveGrid CompactUnary

def CanonicalPair (v : ℂ × ℂ) : Prop := v = (0,1) ∨ v.1 = 1

def canonicalAntipode (v : ℂ × ℂ) : ℂ × ℂ := by
  classical
  exact if v.1 = 0 then (1,0) else if v.2 = 0 then (0,1) else (1, -(star v.2)⁻¹)

def rayPartner (v : ℂ × ℂ) : ℂ × ℂ := by
  classical
  exact if CanonicalPair v then canonicalAntipode v else v

def pairEffect (v : ℂ × ℂ) : UnaryEffect := fun _ x => if x 0 then v.2 else v.1

theorem canonicalPair_nonzero {v : ℂ × ℂ} (h : CanonicalPair v) : NonzeroRay v := by
  rcases h with rfl | h
  · exact Or.inr one_ne_zero
  · exact Or.inl (by rw [h]; exact one_ne_zero)

theorem canonicalAntipode_canonical {v : ℂ × ℂ} (h : CanonicalPair v) :
    CanonicalPair (canonicalAntipode v) := by
  classical
  unfold canonicalAntipode
  split_ifs <;> simp [CanonicalPair]

theorem canonicalAntipode_involutive {v : ℂ × ℂ} (h : CanonicalPair v) :
    canonicalAntipode (canonicalAntipode v) = v := by
  classical
  rcases v with ⟨a,b⟩
  rcases h with h | h
  · cases h
    simp [canonicalAntipode]
  · change a = 1 at h
    subst a
    by_cases hb : b=0
    · subst b; simp [canonicalAntipode]
    · simp [canonicalAntipode, hb, star_ne_zero.mpr hb]

theorem rayPartner_involutive : Function.Involutive rayPartner := by
  intro v
  classical
  by_cases h : CanonicalPair v
  · simp only [rayPartner, h, ite_true, canonicalAntipode_canonical h,
      canonicalAntipode_involutive h]
  · simp [rayPartner, h]

theorem rayPartner_orthogonal {v : ℂ × ℂ} (h : CanonicalPair v) :
    ∑ x, pairEffect v Fin.elim0 x * star (pairEffect (rayPartner v) Fin.elim0 x) = 0 := by
  classical
  rw [unary_sum]
  simp only [pairEffect, ite_true, Bool.false_eq_true, ite_false]
  rw [rayPartner, if_pos h]
  rcases v with ⟨a,b⟩
  rcases h with h | h
  · cases h
    simp [canonicalAntipode]
  · change a=1 at h
    subst a
    by_cases hb : b=0
    · subst b; simp [canonicalAntipode]
    · simp [canonicalAntipode, hb, star_ne_zero.mpr hb]

theorem canonical_orthogonal_unique {v u : ℂ × ℂ}
    (hv : CanonicalPair v) (hu : CanonicalPair u)
    (ho : v.1 * star u.1 + v.2 * star u.2 = 0) : u = rayPartner v := by
  classical
  rw [rayPartner, if_pos hv]
  rcases v with ⟨a,b⟩
  rcases u with ⟨c,d⟩
  rcases hv with hv | hv
  · cases hv
    have hd : d=0 := by simpa using ho
    rcases hu with hu | hu
    · cases hu; simp at hd
    · change c=1 at hu
      subst c; subst d
      simp [canonicalAntipode]
  · change a=1 at hv
    subst a
    by_cases hb : b=0
    · subst b
      have hc : c=0 := by simpa using ho
      rcases hu with hu | hu
      · cases hu; simp [canonicalAntipode]
      · change c=1 at hu
        exact False.elim (zero_ne_one (hc.symm.trans hu))
    · rcases hu with hu | hu
      · cases hu
        simp at ho
        exact False.elim (hb ho)
      · change c=1 at hu
        subst c
        have hd : star d = -b⁻¹ := by
          have ho' : 1 + b * star d = 0 := by simpa using ho
          apply (mul_left_cancel₀ hb)
          rw [mul_neg, mul_inv_cancel₀ hb]
          linear_combination ho'
        have hd' : d = -(star b)⁻¹ := by
          simpa using congrArg star hd
        simp [canonicalAntipode, hb, hd']

theorem pairEffect_ne_zero {v : ℂ × ℂ} (hv : NonzeroRay v) : pairEffect v ≠ 0 := by
  intro h
  rcases hv with h0 | h1
  · exact h0 (congrArg (fun e : UnaryEffect => e Fin.elim0 (fun _ => false)) h)
  · exact h1 (congrArg (fun e : UnaryEffect => e Fin.elim0 (fun _ => true)) h)

theorem canonicalPair_distinct {v u : ℂ × ℂ} (hv : CanonicalPair v) (hu : CanonicalPair u)
    (hne : v ≠ u) : DistinctRays v u := by
  rcases hv with rfl | hv <;> rcases hu with rfl | hu
  · exact False.elim (hne rfl)
  · simp [DistinctRays, hu]
  · simp [DistinctRays, hv]
  · intro h
    apply hne
    apply Prod.ext
    · exact hv.trans hu.symm
    · simpa [hv, hu] using h.symm

end AmplitudeNorm.CoherentMeasurementRecovery
