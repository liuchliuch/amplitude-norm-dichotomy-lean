import AmplitudeNorm.CoherentReversiblePencilRecoveryWitness
import AmplitudeNorm.CoherentMeasurementRecoveryCircuitPencilCoordinatesWedge

/-! Paper Corollary inf:nonconstant-pencil from the original hypotheses.
There is no supplied pencil, rank minor, branch, genericity, or inverse premise. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.CoherentReversiblePencilRecovery
open MvPolynomial CompactUnary CoherentPencilRecovery CoherentMeasurementRecovery
open CoherentControl ProjectiveGrid

 theorem entangling_unitary_reversible_pencil {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    {n : ℕ} (U : QMatrix n) (hU : ¬IsProductPreserving U)
    (hl : U.conjTranspose*U=1) (hr : U*U.conjTranspose=1)
    (hphysical : U ∈ rectangularClosure G n n) :
    Nonempty (ReversiblePencilWitness G U) := by
  obtain ⟨m,I,O,z,w,fixed,_,hnz,hprep,hP,hD,hPout,hPfree,_,_⟩ :=
    entangler_actual_input_selection hfilter hcoh U hU hl hr
  let V := orderedUnitary U I O
  have hv : orderedPencilTensor U I O = literalPencilTensor V := by
    funext a b c s
    exact orderedPencilTensor_as_source U I O a b c s
  rw [hv] at hP hD hPout hPfree
  rw [literal_determinant_residual] at hD
  have hfixed : ∀ i : Fin (m+1), i ≠ Fin.last m → NonzeroRay (Fin.snoc (α := fun _ : Fin (m+1) => ℂ × ℂ) fixed (0,0) i) := by
    intro i hi
    obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    simpa using hnz j
  have hfixedprep : ∀ i : Fin (m+1), i ≠ Fin.last m →
      pairState (Fin.snoc (α := fun _ : Fin (m+1) => ℂ × ℂ) fixed (0,0) i) ∈ rectangularClosure G 0 1 := by
    intro i hi
    obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    simpa using hprep j
  obtain ⟨E,hE,A₀,A₁,_,_,hi,hlinear,B,hB,hBR,hgood⟩ :=
    all_preparable_reversible_pencil_of_witness hfilter hcoh (m+1) V
      (orderedUnitary_left_unitary U hl I O) (orderedUnitary_available U hphysical I O)
      (Fin.last m) (Fin.snoc fixed (0,0)) hfixed hfixedprep _ (fun _ => 2)
      hPout hPfree hP hD
      ((fun _ => z.2),(fun _ => z.1)) ((fun _ => w.2),(fun _ => w.1))
      (literal_independenceMinor_residual_eval V fixed z w)
  exact ⟨{
    m := m
    inputOrder := I
    outputOrder := O
    fixed := fixed
    effects := E
    fixed_available := hprep
    fixed_nonzero := hnz
    effects_available := hE
    A₀ := A₀
    A₁ := A₁
    row₀ := ((fun _ => z.2),(fun _ => z.1))
    row₁ := ((fun _ => w.2),(fun _ => w.1))
    independent := hi
    literal := hlinear
    exceptions := B
    exceptions_finite := hB
    exceptions_preparable := hBR
    canonical_available := hgood }⟩

/-- An original native entangler supplies every required physical hypothesis. -/
theorem native_nonconstant_reversible_pencil {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (g : Fin G.gateCount) (hg : ¬IsProductPreserving (G.matrix g)) :
    Nonempty (ReversiblePencilWitness G (G.matrix g)) := by
  apply entangling_unitary_reversible_pencil hfilter hcoh (G.matrix g) hg
    (G.left_unitary g) (G.right_unitary g)
  simpa only [nativeGadget_matrix] using rectangular_actual_mem (nativeGadget G g)

end AmplitudeNorm.CoherentReversiblePencilRecovery
