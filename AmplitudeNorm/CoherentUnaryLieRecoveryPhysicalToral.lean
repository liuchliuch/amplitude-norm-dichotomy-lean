import AmplitudeNorm.CoherentUnaryLieRecoveryPhysical

/-! A nonzero projective physical toral Lie algebra forces an invariant unordered
eigenpair for the whole reversible group, including disconnected elements.
Nonzero tracefree Lie is explicit; raw scalar-saturated GL nondiscreteness does
not establish it. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The toral supporting axis can be chosen unit without changing its matrix line. -/
theorem matrixToral_unit_axis (L : LieSubalgebra ℝ UnaryMatrix) (hL : MatrixToral L) :
    ∃ n : Vector, n ⬝ᵥ n = 1 ∧ ∀ M ∈ L, ∃ z : ℂ, M = z • pauli n := by
  obtain ⟨n,hn,htor⟩ := hL
  obtain ⟨m,hm,hline,hplane⟩ := exists_unit_axis_same_line_plane hn
  have hnmem : n ∈ Submodule.span ℝ {m} := by rw [hline]; exact Submodule.subset_span (by simp)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hnmem
  refine ⟨m,hm,?_⟩
  intro M hM
  obtain ⟨z,hz⟩ := htor M hM
  refine ⟨z * (r : ℂ), ?_⟩
  rw [hz,← hr,pauli_smul,RCLike.real_smul_eq_coe_smul (K := ℂ),smul_smul]
  rfl

/-- A nonzero toral direction suffices for normalization of its whole complex
line; a zero tracefree Lie algebra would not suffice. -/
theorem pauli_line_of_nonzero_toral_normalizer (L : LieSubalgebra ℝ UnaryMatrix)
    {n : Vector} (htor : ∀ M ∈ L, ∃ z : ℂ, M = z • pauli n)
    (hnonzero : ∃ M ∈ L, M ≠ 0) (U : UnaryMatrixˣ)
    (hnorm : ∀ M ∈ L, unaryConj U M ∈ L) :
    ∃ z : ℂ, unaryConj U (pauli n) = z • pauli n := by
  obtain ⟨M,hM,hMn⟩ := hnonzero
  obtain ⟨c,hc⟩ := htor M hM
  have hc0 : c ≠ 0 := by intro hz; apply hMn; simp [hc,hz]
  obtain ⟨d,hd⟩ := htor _ (hnorm M hM)
  rw [hc,unaryConj_smul] at hd
  have he := congrArg (fun N : UnaryMatrix => c⁻¹ • N) hd
  refine ⟨c⁻¹ * d, ?_⟩
  simpa [smul_smul,inv_mul_cancel₀ hc0] using he

/-- The physical reversible group has one common invariant unordered pole pair
in every nonzero toral tracefree-Lie branch. -/
theorem physical_toral_invariant_pair (G : Library)
    (htor : MatrixToral (physicalUnaryLie G))
    (hnonzero : ∃ M ∈ physicalUnaryLie G, M ≠ 0) :
    ∃ n : Vector, n ⬝ᵥ n = 1 ∧ ∀ U : UnaryMatrixˣ, U ∈ physicalUnaryGroup G →
      ((unaryConj U (polePlus n) = polePlus n ∧ unaryConj U (poleMinus n) = poleMinus n) ∨
       (unaryConj U (polePlus n) = poleMinus n ∧ unaryConj U (poleMinus n) = polePlus n)) := by
  obtain ⟨n,hn,hline⟩ := matrixToral_unit_axis _ htor
  refine ⟨n,hn,?_⟩
  intro U hU
  apply pauli_normalizer_preserves_pole_pair U hn
  exact pauli_line_of_nonzero_toral_normalizer _ hline hnonzero U
    (fun M hM => physicalUnaryLie_normalized G U hU hM)

end AmplitudeNorm.CoherentUnaryLieRecovery
