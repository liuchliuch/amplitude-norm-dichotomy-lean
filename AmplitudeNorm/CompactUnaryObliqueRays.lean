import AmplitudeNorm.CompactUnaryAxisAction

/-! A nonoctahedral available ray set containing computational and coherent
rays contains two oblique unoriented axes. This supplies two non-MUB actual
orthogonal bases for the nonharmonic contraction argument. -/
noncomputable section
namespace AmplitudeNorm.CompactUnary
open Matrix

theorem coherent_bloch_not_poles (v : ℂ × ℂ) (h0 : v.1 ≠ 0) (h1 : v.2 ≠ 0) :
    bloch v ≠ blochZ ∧ bloch v ≠ -blochZ := by
  constructor
  · have h := distinctRays_bloch_ne v (1,0) (Or.inl h0) (Or.inl one_ne_zero)
      (by simpa [ProjectiveGrid.DistinctRays] using Ne.symm h1)
    simpa only [bloch_second_zero 1 one_ne_zero] using h
  · have h := distinctRays_bloch_ne v (0,1) (Or.inl h0) (Or.inr one_ne_zero)
      (by simpa [ProjectiveGrid.DistinctRays] using h0)
    simpa only [bloch_first_zero 1 one_ne_zero] using h

/-- Failure of octahedral containment forces two actual nonparallel,
nonorthogonal Bloch axes. No fifth-ray hypothesis is present. -/
theorem exists_actual_oblique_rays {G : Library} (hcoh : G.HasForwardCoherence)
    (hno : ¬ HasBlochOctahedron G) :
    ∃ A B : Gadget G 0 1, A.matrix ≠ 0 ∧ B.matrix ≠ 0 ∧
      bloch (rayCoordinates B) ≠ bloch (rayCoordinates A) ∧
      bloch (rayCoordinates B) ≠ -bloch (rayCoordinates A) ∧
      bloch (rayCoordinates A) ⬝ᵥ bloch (rayCoordinates B) ≠ 0 := by
  obtain ⟨S,h0,h1⟩ := hcoh
  let A : Gadget G 0 1 := LiveWireNetwork.prepare G (fun _ : Fin 1 => false)
  have hA : A.matrix ≠ 0 := by
    apply (state_ne_zero_iff A).mpr
    simp [A,rayCoordinates,ProjectiveGrid.NonzeroRay,LiveWireNetwork.prepare_matrix]
  have hAZ : bloch (rayCoordinates A) = blochZ := bloch_computational_false G
  have hS : S.matrix ≠ 0 := (state_ne_zero_iff S).mpr (Or.inl h0)
  have hBS := bloch_unit (rayCoordinates S) (Or.inl h0)
  obtain ⟨hne,hne'⟩ := coherent_bloch_not_poles (rayCoordinates S) h0 h1
  by_cases hperp : blochZ ⬝ᵥ bloch (rayCoordinates S) = 0
  · have hex : ∃ R : Gadget G 0 1, R.matrix ≠ 0 ∧
        ¬ InAxisOctahedron blochZ (bloch (rayCoordinates S)) (bloch (rayCoordinates R)) := by
      by_contra! hn
      exact hno ⟨blochZ,bloch (rayCoordinates S),blochZ_unit,hBS,hperp,hn⟩
    obtain ⟨R,hR,hout⟩ := hex
    have hrZ : bloch (rayCoordinates R) ≠ blochZ := fun h => hout (Or.inl h)
    have hrZ' : bloch (rayCoordinates R) ≠ -blochZ := fun h => hout (Or.inr (Or.inl h))
    have hrS : bloch (rayCoordinates R) ≠ bloch (rayCoordinates S) :=
      fun h => hout (Or.inr (Or.inr (Or.inl h)))
    have hrS' : bloch (rayCoordinates R) ≠ -bloch (rayCoordinates S) :=
      fun h => hout (Or.inr (Or.inr (Or.inr (Or.inl h))))
    by_cases hRZ : bloch (rayCoordinates R) ⬝ᵥ blochZ = 0
    · have hRS : bloch (rayCoordinates R) ⬝ᵥ bloch (rayCoordinates S) ≠ 0 := by
        intro hz
        have hBR := bloch_unit _ ((state_ne_zero_iff R).mp hR)
        exact hout (perpendicular_intersection_octahedron blochZ_unit hBS hperp
          ⟨hBR,Or.inr (Or.inr hRZ)⟩ ⟨hBR,Or.inr (Or.inr hz)⟩)
      exact ⟨S,R,hS,hR,hrS,hrS',by rwa [dotProduct_comm]⟩
    · exact ⟨A,R,hA,hR,by rwa [hAZ],by rwa [hAZ],by rwa [hAZ,dotProduct_comm]⟩
  · exact ⟨A,S,hA,hS,by rwa [hAZ],by rwa [hAZ],by rwa [hAZ]⟩

/-- The oblique axes come with literal actual orthogonal complement gadgets,
not merely mathematical eigenvectors. -/
theorem exists_actual_oblique_bases {G : Library} (hG : ¬ G.HasUnaryFilter)
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence)
    (hno : ¬ HasBlochOctahedron (DaggerLibrary.library G)) :
    ∃ A A' B B' : Gadget (DaggerLibrary.library G) 0 1,
      A.matrix ≠ 0 ∧ A'.matrix ≠ 0 ∧ B.matrix ≠ 0 ∧ B'.matrix ≠ 0 ∧
      (∑ x, star (A.matrix x Fin.elim0) * A'.matrix x Fin.elim0) = 0 ∧
      (∑ x, star (B.matrix x Fin.elim0) * B'.matrix x Fin.elim0) = 0 ∧
      bloch (rayCoordinates B) ≠ bloch (rayCoordinates A) ∧
      bloch (rayCoordinates B) ≠ -bloch (rayCoordinates A) ∧
      bloch (rayCoordinates A) ⬝ᵥ bloch (rayCoordinates B) ≠ 0 := by
  obtain ⟨A,B,hA,hB,hd,hd',hobl⟩ := exists_actual_oblique_rays hcoh hno
  obtain ⟨A',hA',hAA'⟩ := exists_orthogonal_state hG A hA
  obtain ⟨B',hB',hBB'⟩ := exists_orthogonal_state hG B hB
  exact ⟨A,A',B,B',hA,hA',hB,hB',hAA',hBB',hd,hd',hobl⟩

end AmplitudeNorm.CompactUnary
