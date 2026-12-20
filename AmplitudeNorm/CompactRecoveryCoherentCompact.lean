import AmplitudeNorm.CompactRecoveryMonomialContractions
import AmplitudeNorm.CompactRecoveryOctahedronFrame
import AmplitudeNorm.CompactUnaryFixedAxisFrame

/-! The coherent compact branch of the original dichotomy, with all
nonharmonic-grid, coordinate-frame, state-induction and Choi premises
eliminated. No frame is asserted to be an available physical gate. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactUnary CompactAxis CompactGHZ Matrix

theorem all_native_product_of_common_monomial_frame {G : Library}
    (hG : ¬ G.HasUnaryFilter) (hcoh : (DaggerLibrary.library G).HasForwardCoherence)
    (hno : ¬ HasBlochOctahedron (DaggerLibrary.library G))
    (F : QubitMatrix) (hF : IsUnitary F)
    (hf : ∀ S : Gadget (DaggerLibrary.library G) 1 1, S.matrix.det ≠ 0 →
      Diagonal (F * finUnary S.matrix * F.conjTranspose) ∨
      Antidiagonal (F * finUnary S.matrix * F.conjTranspose)) :
    ∀ g, IsProductPreserving (G.matrix g) := by
  let V : Matrix Bool Bool ℂ := F.conjTranspose.submatrix finTwoEquiv.symm finTwoEquiv.symm
  have hVs : V.submatrix finTwoEquiv finTwoEquiv = F.conjTranspose := by
    ext a b
    simp [V]
  have hVcs : V.conjTranspose.submatrix finTwoEquiv finTwoEquiv = F := by
    rw [← Matrix.conjTranspose_submatrix, hVs, conjTranspose_conjTranspose]
  have hVc : V.conjTranspose = F.submatrix finTwoEquiv.symm finTwoEquiv.symm := by
    simp [V]
  have hVl : V.conjTranspose*V=1 := by
    rw [hVc]
    change F.submatrix finTwoEquiv.symm finTwoEquiv.symm *
      F.conjTranspose.submatrix finTwoEquiv.symm finTwoEquiv.symm = 1
    rw [Matrix.submatrix_mul_equiv, hF.2, Matrix.submatrix_one_equiv]
  have hVr : V*V.conjTranspose=1 := by
    rw [hVc]
    change F.conjTranspose.submatrix finTwoEquiv.symm finTwoEquiv.symm *
      F.submatrix finTwoEquiv.symm finTwoEquiv.symm = 1
    rw [Matrix.submatrix_mul_equiv, hF.1, Matrix.submatrix_one_equiv]
  intro g
  let T := DaggerLibrary.embedGadget (nativeGadget G g)
  have hT : T.matrix = G.matrix g := by
    rw [DaggerLibrary.embedGadget_matrix, nativeGadget_matrix]
  have hl : T.matrix.conjTranspose*T.matrix=1 := by rw [hT]; exact G.left_unitary g
  have hr : T.matrix*T.matrix.conjTranspose=1 := by rw [hT]; exact G.right_unitary g
  have hp := actual_unitary_product_of_common_frame hG hcoh hno V hVl hVr
    (by simpa only [hVs,hVcs] using hf) T hl hr
  rw [hT] at hp
  exact LocalProductMatrices.isProductPreserving_of_localUnitaryPermutation hp

/-- Original coherent no-filter rigidity. The only assumptions are the
original absence of a unary filter and actual coherence in the dagger library. -/
theorem easy_of_no_filter_and_coherence {G : Library} (hG : ¬ G.HasUnaryFilter)
    (hcoh : (DaggerLibrary.library G).HasForwardCoherence) : G.IsEasy := by
  classical
  by_cases hp : ∀ g, IsProductPreserving (G.matrix g)
  · exact Or.inr (Or.inl hp)
  · push Not at hp
    obtain ⟨g,hg⟩ := hp
    by_cases ho : HasBlochOctahedron (DaggerLibrary.library G)
    · exact easy_of_bloch_octahedron hG hcoh ho
    · rcases octahedron_or_common_monomial_frame hG hcoh g hg with h | ⟨F,hF,hf⟩
      · exact (ho h).elim
      · exact (hg (all_native_product_of_common_monomial_frame hG hcoh ho F hF hf g)).elim

end AmplitudeNorm.CompactRecovery
