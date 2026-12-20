import AmplitudeNorm.ConditionalPairingLift
import AmplitudeNorm.SixOddConnectivity
import AmplitudeNorm.RealComplexControlIntegration

/-! Complete odd-sector real matrix control from the actual common-frame
hopping and pairing controls. All graph certificates are kernel checked. -/
namespace AmplitudeNorm.SixOddMatrixUnits
open PhysicalRestrictionClosure SelectedSectorWords ConditionalHopping ConditionalPairing
open ConditionalSectorControl CircuitUnitarity FramedSectorControl
attribute [local instance 100] LieRing.ofAssociativeRing

abbrev Vertex := SixOddConnectivity.Vertex

theorem units_of_controls (L : LieSubalgebra ℝ (Matrix Vertex Vertex ℂ))
    (hh : ∀ p : Fin 2 ↪ Fin 6, restrict sixOdd (liftMatrix p (PhysicalHopping.hopping true)) ∈ L)
    (hp : ∀ p : Fin 2 ↪ Fin 6, ∀ v : Bool, restrict sixOdd (liftMatrix p (PairingMatrixAlgebra.pairing v)) ∈ L)
    (i j : Vertex) (hij : i ≠ j) : Matrix.single i j (1 : ℂ) ∈ L := by
  obtain ⟨path⟩ := SixOddConnectivity.preconnected i j
  apply SixWeightMatrixUnits.single_mem_of_walk L SixOddConnectivity.graph ?_ path hij
  intro y x he
  obtain ⟨a,b,hab,hya,hyb,hout⟩ := SixOddConnectivity.edge_flip x y he
  let P := restrictionPreimage sixOdd L
  obtain ⟨hhop,hup,hdown⟩ := ConditionalPairingLift.restriction_controls L hh hp
  have hfull : Matrix.single y.val x.val (1 : ℂ) ∈ P := by
    cases hxa : x.val a <;> cases hxb : x.val b
    · exact raising_pair_single_mem P hhop hup a b hab x.val y.val
        (by simpa [hxa] using hya) hxa (by simpa [hxb] using hyb) hxb hout
    · exact exchange_single_mem P hhop a b hab x.val y.val
        (by simpa [hxa] using hya) hxa (by simpa [hxb] using hyb) hxb hout
    · exact exchange_single_mem P hhop b a hab.symm x.val y.val
        (by simpa [hxb] using hyb) hxb (by simpa [hxa] using hya) hxa
        (fun i hi hj => hout i hj hi)
    · exact lowering_pair_single_mem P hhop hdown a b hab x.val y.val
        (by simpa [hxa] using hya) hxa (by simpa [hxb] using hyb) hxb hout
  have hs : restrict sixOdd (Matrix.single y.val x.val (1 : ℂ)) = Matrix.single y x 1 := by
    classical
    ext u v
    simp only [restrict_apply,Matrix.single_apply,Subtype.ext_iff]
  exact hs ▸ hfull.2

/-- The original odd branch supplies a single algebraic frame in whose exact
physical reversible closure all real off-diagonal units are generated. -/
theorem physical_units {G : Library} (hG : ¬ G.HasForwardCoherence) (hf : G.HasUnaryFilter)
    (hW : ¬ AllSelectedWeight G) :
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧ D.entry false=1 ∧
      ∀ i j : Vertex, i ≠ j → Matrix.single i j (1 : ℂ) ∈
        ClosedSubgroupLie.closedMatrixLieSubalgebra (framedSectorGroup D G sixOdd)
          (framedSectorGroup_closed D G sixOdd) := by
  obtain ⟨D,hDa,hD0,hh,hp⟩ := sixOdd_real_controls hG hf hW
  exact ⟨D,hDa,hD0,units_of_controls _ (fun p => hh p true) hp⟩

/-- Embedded SL(32,R) containment, with the frame only as coordinates. -/
theorem sixOdd_real_SL {G : Library} (hG : ¬ G.HasForwardCoherence) (hf : G.HasUnaryFilter)
    (hW : ¬ AllSelectedWeight G) :
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧ D.entry false=1 ∧
      (RealComplexControlIntegration.realSLtoComplexGL (ι := Vertex)).range ≤
        framedSectorGroup D G sixOdd := by
  obtain ⟨D,hDa,hD0,hE⟩ := physical_units hG hf hW
  exact ⟨D,hDa,hD0,RealComplexControlIntegration.real_sl_le_of_units _
    (framedSectorGroup_closed D G sixOdd) hE⟩

end AmplitudeNorm.SixOddMatrixUnits
