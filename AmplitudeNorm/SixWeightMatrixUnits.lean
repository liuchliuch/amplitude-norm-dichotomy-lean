import AmplitudeNorm.SixWeightConnectivity
import AmplitudeNorm.PhysicalSectorHopping
import AmplitudeNorm.PhysicalControlIntegration

namespace AmplitudeNorm.SixWeightMatrixUnits
open PhysicalRestrictionClosure SelectedSectorWords
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The walk propagation is over the real Lie algebra of complex matrices;
no closure under complex scalars is assumed. -/
theorem single_mem_of_walk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : LieSubalgebra ℝ (Matrix ι ι ℂ)) (Γ : SimpleGraph ι)
    (hedge : ∀ i j, Γ.Adj i j → Matrix.single i j (1 : ℂ) ∈ L)
    {i j : ι} (p : Γ.Walk i j) (hij : i ≠ j) : Matrix.single i j (1 : ℂ) ∈ L := by
  induction p with
  | nil => exact (hij rfl).elim
  | @cons i k j hik p ih =>
    by_cases hkj : k=j
    · subst k; exact hedge i j hik
    · rw [← MatrixUnitControl.bracket_single_chain i k j hij]
      exact L.lie_mem (hedge i k hik) (ih hkj)

theorem units_of_hopping
    (L : LieSubalgebra ℝ (Matrix SixWeightConnectivity.Vertex SixWeightConnectivity.Vertex ℂ))
    (hh : ∀ p : Fin 2 ↪ Fin 6, restrict sixWeight
      (CircuitUnitarity.liftMatrix p (PhysicalHopping.hopping true)) ∈ L)
    (i j : SixWeightConnectivity.Vertex) (hij : i ≠ j) : Matrix.single i j (1 : ℂ) ∈ L := by
  obtain ⟨p⟩ := SixWeightConnectivity.preconnected i j
  apply single_mem_of_walk L SixWeightConnectivity.graph ?_ p hij
  intro y x h
  obtain ⟨a,b,hab,hya,hxa,hyb,hxb,hout⟩ := SixWeightConnectivity.edge_exchange x y h
  exact ConditionalSectorControl.restricted_exchange_mem (k := 4) 3 L hh a b hab x y hya hxa hyb hxb hout

/-- Actual six-rail selected words generate every real matrix unit on the
exact weight-three sector, from the paper's original physical hypotheses. -/
theorem physical_units {G : Library} (hG : ¬ G.HasForwardCoherence) (hf : G.HasUnaryFilter)
    (hW : AllSelectedWeight G) (i j : SixWeightConnectivity.Vertex) (hij : i ≠ j) :
    Matrix.single i j (1 : ℂ) ∈ ClosedSubgroupLie.closedMatrixLieSubalgebra
      (sectorGroup G sixWeight) (isClosed_sectorGroup G sixWeight) := by
  apply units_of_hopping _ ?_ i j hij
  intro p
  exact PhysicalSectorHopping.sixWeight_hopping_generator hG hf hW p true

end AmplitudeNorm.SixWeightMatrixUnits
