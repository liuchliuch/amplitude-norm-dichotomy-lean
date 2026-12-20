import AmplitudeNorm.CompactRecoveryPhysicalCup

/-! End-to-end compact classification in coordinates where actual unary
rays are Pauli axes and an actual plus ray is available. The two coordinate
hypotheses are explicit parameters of this step. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactStabilizer CompactUnary

theorem native_clifford_of_unary_axes {G : Library} (hG : ¬ G.HasUnaryFilter)
    (haxis : UnaryPauliAxes G)
    (R : Gadget (DaggerLibrary.library G) 0 1) (z : ℂ) (hz : z ≠ 0)
    (hR : ∀ b : Bits 1, R.matrix b Fin.elim0 = z)
    (g : Fin G.gateCount) (hg : ¬ IsProductPreserving (G.matrix g)) :
    ∀ j, IsClifford (G.matrix j) := by
  have hcoh : (DaggerLibrary.library G).HasForwardCoherence :=
    ⟨R, by rw [hR]; exact hz, by rw [hR]; exact hz⟩
  obtain ⟨C,W,c,hc,hWl,hWr,hC⟩ := exists_actual_unitary_cup hG hcoh g hg
  have hst := all_actual_states_stabilizer hG haxis R z hz hR
  intro j
  let T := DaggerLibrary.embedGadget (nativeGadget G j)
  have ht : T.matrix = G.matrix j := by rw [DaggerLibrary.embedGadget_matrix, nativeGadget_matrix]
  have hTl : T.matrix.conjTranspose*T.matrix = 1 := by rw [ht]; exact G.left_unitary j
  have hTr : T.matrix*T.matrix.conjTranspose = 1 := by rw [ht]; exact G.right_unitary j
  simpa only [ht] using all_unitaries_clifford_of_states_and_cup hst C W c hc hWl hWr hC
    (G.arity j) T hTl hTr

/-- This conclusion is the original easy predicate. Its additional unary
axis and actual-plus hypotheses are visible and are not claimed to follow
from no-filter alone. -/
theorem easy_of_unary_pauli_axes {G : Library} (hG : ¬ G.HasUnaryFilter)
    (haxis : UnaryPauliAxes G)
    (R : Gadget (DaggerLibrary.library G) 0 1) (z : ℂ) (hz : z ≠ 0)
    (hR : ∀ b : Bits 1, R.matrix b Fin.elim0 = z) : G.IsEasy := by
  classical
  by_cases hp : ∀ g, IsProductPreserving (G.matrix g)
  · exact Or.inr (Or.inl hp)
  · push Not at hp
    obtain ⟨g,hg⟩ := hp
    have hcl := native_clifford_of_unary_axes hG haxis R z hz hR g hg
    apply Or.inr ∘ Or.inr
    let D : DiagonalUnaryFrame := ⟨fun _ => 1, by intro b; norm_num⟩
    refine ⟨D, ?_⟩
    intro j
    have he : D.conjugate (G.matrix j) = G.matrix j := by
      ext y x
      simp [D, DiagonalUnaryFrame.conjugate, DiagonalUnaryFrame.tensorEntry]
    rw [he]
    exact hcl j

end AmplitudeNorm.CompactRecovery
