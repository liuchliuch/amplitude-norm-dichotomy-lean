import AmplitudeNorm.CompactRecoveryObliqueCertificate
import AmplitudeNorm.CompactRecoveryRayAxes

/-! A literal four-state nonharmonic boundary alphabet from the original
compact hypotheses, without a projective availability assumption. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactUnary CompactAxis CompactGHZ ProjectiveGrid

theorem exists_actual_nonharmonic_grid {G : Library} (hG : ¬ G.HasUnaryFilter)
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence)
    (hno : ¬ HasBlochOctahedron (DaggerLibrary.library G)) :
    ∃ R : Fin 4 → Gadget (DaggerLibrary.library G) 0 1,
      (∀ k, (R k).matrix ≠ 0) ∧
      (∀ i j, i ≠ j → DistinctRays (rayCoordinates (R i)) (rayCoordinates (R j))) ∧
      ¬ ProjectivelyHarmonic (fun k => rayCoordinates (R k)) := by
  obtain ⟨A,A',B,B',ha,ha',hb,hb',haa,hbb,hd,hd',ho⟩ :=
    exists_actual_oblique_bases hG hcoh hno
  let v (R : Gadget (DaggerLibrary.library G) 0 1) : Fin 2 → ℂ :=
    ![(rayCoordinates R).1,(rayCoordinates R).2]
  have hn (R : Gadget (DaggerLibrary.library G) 0 1) (hR : R.matrix ≠ 0) : v R ≠ 0 := by
    intro he
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    rcases (state_ne_zero_iff R).mp hR with h | h
    · exact h (by simpa [v] using h0)
    · exact h (by simpa [v] using h1)
  have hi (R S : Gadget (DaggerLibrary.library G) 0 1)
      (h : (∑ x, star (R.matrix x Fin.elim0) * S.matrix x Fin.elim0) = 0) :
      star (v R 0) * v S 0 + star (v R 1) * v S 1 = 0 := by
    simpa [sum_unary_bits, v, rayCoordinates] using h
  have hv (R : Gadget (DaggerLibrary.library G) 0 1) : vectorRay (v R) = rayCoordinates R := rfl
  have hh := oblique_orthogonal_bases_nonharmonic (v A) (v A') (v B) (v B')
    (hn A ha) (hn A' ha') (hn B hb) (hn B' hb') (hi A A' haa) (hi B B' hbb)
    (by simpa only [hv] using hd) (by simpa only [hv] using hd') (by simpa only [hv] using ho)
  let R : Fin 4 → Gadget (DaggerLibrary.library G) 0 1 := ![A,A',B,B']
  have he : (fun k => rayCoordinates (R k)) =
      ![vectorRay (v A),vectorRay (v A'),vectorRay (v B),vectorRay (v B')] := by
    funext k; fin_cases k <;> rfl
  refine ⟨R,?_,?_,?_⟩
  · intro k; fin_cases k
    · exact ha
    · exact ha'
    · exact hb
    · exact hb'
  · simpa only [← he] using hh.1
  · simpa only [← he] using hh.2

end AmplitudeNorm.CompactRecovery
