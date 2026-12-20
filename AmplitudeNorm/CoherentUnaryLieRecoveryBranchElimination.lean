import AmplitudeNorm.CoherentUnaryLieRecoveryGeneralPencil
import AmplitudeNorm.CoherentUnaryLieRecoveryPhysicalToral
import AmplitudeNorm.CoherentUnaryLieRecoveryControlBridge

/-! Toral and compact branch elimination for the actual physical Lie algebra.
Compactness first supplies all projective preparations; only then is complex
cofinite pencil availability extended by closedness. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume
open scoped Topology Matrix.Norms.L2Operator

/-- A nonzero idempotent has a nonzero fixed column. -/
theorem projection_has_fixed_vector (P : UnaryMatrix) (hP : P * P = P) (hn : P ≠ 0) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ P *ᵥ v = v := by
  have hex : ∃ j : Fin 2, (fun i => P i j) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hn
    ext i j
    exact congrFun (h j) i
  obtain ⟨j,hj⟩ := hex
  refine ⟨fun i => P i j,hj,?_⟩
  ext i
  exact congrArg (fun M : UnaryMatrix => M i j) hP

theorem pauli_eigenvector_collinear {n : Vector} (v x : Fin 2 → ℂ)
    (s : ℂ) (hs : s ≠ 0) (hv : pauli n *ᵥ v = s • v) (hx : pauli n *ᵥ x = s • x) :
    x 0 * v 1 = v 0 * x 1 := by
  by_contra hd
  have hh := trace_of_two_eigenvectors (pauli n) x v hd s s hx hv
  simp only [pauli_trace] at hh
  apply hs
  linear_combination (-1/2 : ℂ) * hh

/-- Every nonzero toral physical Lie branch yields a unitary monomial frame,
using genuine Pauli eigenspaces and full-group normalization. -/
theorem physical_toral_excluded_by_no_frame (G : Library)
    (hno : NoUnitaryMonomialFrame G) (hnonzero : ∃ X ∈ physicalUnaryLie G, X ≠ 0) :
    ¬ MatrixToral (physicalUnaryLie G) := by
  intro htor
  obtain ⟨n,hn,hline⟩ := matrixToral_unit_axis _ htor
  have hp := pole_projection_identities hn
  have hpt := pole_trace n
  have hp0 : polePlus n ≠ 0 := by intro hz; simp [hz] at hpt
  have hm0 : poleMinus n ≠ 0 := by intro hz; simp [hz] at hpt
  obtain ⟨v,hv,hpv⟩ := projection_has_fixed_vector (polePlus n) hp.1 hp0
  obtain ⟨w,hw,hmw⟩ := projection_has_fixed_vector (poleMinus n) hp.2.1 hm0
  have hvEig : pauli n *ᵥ v = (1 : ℂ) • v := by simpa using (polePlus_fixed_iff n v).mp hpv
  have hwEig : pauli n *ᵥ w = (-1 : ℂ) • w := by simpa using (poleMinus_fixed_iff n w).mp hmw
  have horth : vectorPair v w = 0 :=
    orthogonal_of_adjoint_fixed_eigenrays (pauli n) v w hv 1 (-1) 1 (by norm_num)
      hvEig hwEig (by simpa using hvEig)
  obtain ⟨V,hVl,hVr,hmono⟩ := orthogonal_pair_bool_unitary_frame v w hv hw horth
  apply hno V hVl hVr
  intro U hU
  apply hmono U
  have hlineU := pauli_line_of_nonzero_toral_normalizer (physicalUnaryLie G)
    hline hnonzero U (fun M hM => physicalUnaryLie_normalized G U hU hM)
  rcases pauli_normalizer_eigenpair U hn hlineU with hfix | hswap
  · obtain ⟨a,ha⟩ := exists_smul_of_collinear hv
      (pauli_eigenvector_collinear v ((U : UnaryMatrix) *ᵥ v) 1 one_ne_zero hvEig (hfix v 1 hvEig))
    obtain ⟨b,hb⟩ := exists_smul_of_collinear hw
      (pauli_eigenvector_collinear w ((U : UnaryMatrix) *ᵥ w) (-1) (by norm_num) hwEig (hfix w (-1) hwEig))
    exact Or.inl ⟨a,b,ha,hb⟩
  · obtain ⟨a,ha⟩ := exists_smul_of_collinear hw
      (pauli_eigenvector_collinear w ((U : UnaryMatrix) *ᵥ v) (-1) (by norm_num) hwEig (hswap v 1 hvEig))
    obtain ⟨b,hb⟩ := exists_smul_of_collinear hv
      (pauli_eigenvector_collinear v ((U : UnaryMatrix) *ᵥ w) 1 one_ne_zero hvEig
        (by simpa using hswap w (-1) hwEig))
    exact Or.inr ⟨a,b,ha,hb⟩

/-- Outside finitely many affine labels, all complex parameters can be compiled
once skew-top control has supplied every nonzero projective preparation. -/
theorem skew_top_general_pencil_all_invertible (G : Library)
    (hK : skewDirections (physicalUnaryLie G) = ⊤)
    (A B : UnaryMatrix) (F : Set (Fin 2 → ℂ))
    (hF : F.Finite) (hFn : ∀ w ∈ F, w ≠ 0)
    (hcompile : GeneralAvailablePencilCompiler G A B F) :
    ∀ z : ℂ, ∀ u : UnaryMatrixˣ, (u : UnaryMatrix) = A + z • B → u ∈ physicalUnaryGroup G := by
  apply closed_group_pencil_mem_of_cofinite _ (isClosed_physicalUnaryGroup G) A B
    ((fun w : Fin 2 → ℂ => w 1 / w 0) '' F) (hF.image _)
  intro z hz u hu
  have ht : (![1,z] : Fin 2 → ℂ) ≠ 0 := by intro h; have := congrFun h 0; simp at this
  have hav := all_unary_vectors_of_skew_top G hK ![1,z] ht
  have havoid : ∀ w ∈ F, (![1,z] : Fin 2 → ℂ) 0 * w 1 ≠ w 0 * (![1,z] : Fin 2 → ℂ) 1 := by
    intro w hw he
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,one_mul] at he
    by_cases hw0 : w 0 = 0
    · have hw1 : w 1 = 0 := by simpa [hw0] using he
      apply hFn w hw; ext i; fin_cases i <;> simp [hw0,hw1]
    · exact hz ⟨w,hw,(div_eq_iff hw0).mpr (by simpa [mul_comm] using he)⟩
  obtain ⟨v,hvH,hv⟩ := hcompile _ ht hav havoid
  have hvu : v = u := Units.ext (by simpa [hu] using hv)
  simpa [hvu] using hvH

/-- Compact exclusion for potentially singular coefficient matrices. A single
actual invertible output is enough to center the four-point obstruction after
all complex invertible output values have been justified. -/
theorem physical_compact_excluded_general_compiler {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (A B : UnaryMatrix) (hi : IndependentPencil A B)
    (F : Set (Fin 2 → ℂ)) (hF : F.Finite) (hFn : ∀ w ∈ F, w ≠ 0)
    (hcompile : GeneralAvailablePencilCompiler G A B F)
    (hK : skewDirections (physicalUnaryLie G) = ⊤) :
    hermitianDirections (physicalUnaryLie G) ≠ ⊥ := by
  have hall := skew_top_general_pencil_all_invertible G hK A B F hF hFn hcompile
  have hfinite := hF.image (fun w : Fin 2 → ℂ => w 1 / w 0)
  obtain ⟨z,hz⟩ := hfinite.exists_notMem
  have ht : (![1,z] : Fin 2 → ℂ) ≠ 0 := by intro h; have := congrFun h 0; simp at this
  have havoid : ∀ w ∈ F, (![1,z] : Fin 2 → ℂ) 0 * w 1 ≠ w 0 * (![1,z] : Fin 2 → ℂ) 1 := by
    intro w hw he
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,one_mul] at he
    by_cases hw0 : w 0 = 0
    · have hw1 : w 1 = 0 := by simpa [hw0] using he
      apply hFn w hw; ext i; fin_cases i <;> simp [hw0,hw1]
    · exact hz ⟨w,hw,(div_eq_iff hw0).mpr (by simpa [mul_comm] using he)⟩
  obtain ⟨v,hvH,hv⟩ := hcompile _ ht (all_unary_vectors_of_skew_top G hK ![1,z] ht) havoid
  have hv' : (v : UnaryMatrix) = A + z • B := by simpa using hv
  have hnon : ¬ ∃ c : ℂ, B = c • (v : UnaryMatrix) := by
    rw [hv']; exact independent_pencil_nonproportional_recenter A B hi z
  apply compact_lie_excluded_by_pencil _ (physicalUnaryLie_adjoint_stable G)
    (physicalUnaryLie_tracefree G) hK v B hnon
  intro t u hu M hM
  apply physicalUnaryLie_normalized G u (hall (z+t) u ?_) hM
  rw [hu,hv']
  module

/-- The actual unary Lie alternative, with all toral/compact/nondiscrete
reasoning proved and the complex branch already in downstream physical-control
type. The compiler and native no-frame theorem are the only remaining inputs. -/
theorem physical_unary_alternative_of_general_compiler {G : Library}
    (hfilter : G.HasUnaryFilter) (hcoh : G.HasForwardCoherence)
    (A B : UnaryMatrix) (hi : IndependentPencil A B)
    (F : Set (Fin 2 → ℂ)) (hF : F.Finite) (hFn : ∀ w ∈ F, w ≠ 0)
    (hcompile : GeneralAvailablePencilCompiler G A B F) (hno : NoUnitaryMonomialFrame G) :
    ThreeWireControlExtension.ComplexControl (PhysicalFlowClosure.physicalLie G 1) ∨
      UnitaryRealForm (physicalUnaryLie G) := by
  have hn := physicalUnaryLie_nonzero_of_general_compiler hfilter hcoh A B hi F hF hFn hcompile hno
  rcases physical_classification_control G with ht | hc | hr | hf
  · exact (physical_toral_excluded_by_no_frame G hno hn ht).elim
  · have hK : skewDirections (physicalUnaryLie G) = ⊤ := by
      apply top_unique
      intro n _
      exact (hc _).mpr ⟨skewPauli_trace n,skewPauli_adjoint n⟩
    have hP : hermitianDirections (physicalUnaryLie G) = ⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      intro n hn
      have hs := ((hc (pauli n)).mp hn).2
      rw [pauli_adjoint] at hs
      have hz : pauli n = 0 := by linear_combination (norm := module) (1/2 : ℝ) • hs
      exact pauli_injective (hz.trans pauli_zero.symm)
    exact (physical_compact_excluded_general_compiler hfilter hcoh A B hi F hF hFn hcompile hK hP).elim
  · exact Or.inr hr
  · exact Or.inl hf

end AmplitudeNorm.CoherentUnaryLieRecovery
