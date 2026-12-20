import AmplitudeNorm.CoherentUnaryLieResumePauli

/-! The missing one-axis case of the real Pauli Lie-algebra classification.
No closed-group, adjoint stability, or physical density assertion is assumed here. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The real plane perpendicular to an axis. -/
def axisPlane (n : Vector) : Submodule ℝ Vector where
  carrier := {x | n ⬝ᵥ x = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; simp_all [dotProduct_add]
  smul_mem' := by intro r x hx; simp_all [dotProduct_smul]

@[simp] theorem mem_axisPlane (n x : Vector) : x ∈ axisPlane n ↔ n ⬝ᵥ x = 0 := Iff.rfl

/-- An axis and its perpendicular plane intersect only in zero. -/
theorem eq_zero_of_axis_mem_perp {n x : Vector} (hn : n ≠ 0)
    (hx : x ∈ Submodule.span ℝ {n}) (hp : n ⬝ᵥ x = 0) : x = 0 := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have hn2 : n ⬝ᵥ n ≠ 0 := fun h => hn (dotProduct_self_eq_zero.mp h)
  have hr : r = 0 := by simpa [dotProduct_smul, hn2] using hp
  simp [hr]

/-- A nonzero invariant direction in the perpendicular plane generates the plane. -/
theorem axisPlane_le_of_nonzero (P : Submodule ℝ Vector) {n p : Vector}
    (hn : n ≠ 0) (hp : p ∈ P) (hp0 : p ≠ 0) (hnp : n ⬝ᵥ p = 0)
    (hinv : ∀ x ∈ P, n ⨯₃ x ∈ P) : axisPlane n ≤ P := by
  intro x hx
  have hnx : n ⬝ᵥ x = 0 := hx
  have hcross : n ⨯₃ (x ⨯₃ p) = 0 := by
    rw [cross_cross_eq_smul_sub_smul']
    simp [hnp, hnx, dotProduct_comm x n]
  obtain ⟨r, hr⟩ := CompactUnary.exists_smul_of_cross_zero hn hcross
  have hc : p ⨯₃ (x ⨯₃ p) ∈ P := by
    rw [hr, map_smul, ← cross_anticomm]
    exact P.smul_mem r (P.neg_mem (hinv p hp))
  rw [cross_cross_eq_smul_sub_smul'] at hc
  have hs := P.add_mem hc (P.smul_mem (x ⬝ᵥ p) hp)
  rw [sub_add_cancel] at hs
  have hn2 : p ⬝ᵥ p ≠ 0 := fun h => hp0 (dotProduct_self_eq_zero.mp h)
  simpa [smul_smul, inv_mul_cancel₀ hn2] using P.smul_mem (p ⬝ᵥ p)⁻¹ hs

/-- Purely real-vector classification of the one-dimensional-skew case.
The first branch is toral; the second has the two Hermitian directions of a
real special-linear Lie algebra. Both bracket hypotheses are essential. -/
theorem axis_invariant_toral_or_plane (P : Submodule ℝ Vector) {n : Vector}
    (hn : n ≠ 0) (hinv : ∀ x ∈ P, n ⨯₃ x ∈ P)
    (hbracket : ∀ x ∈ P, ∀ y ∈ P, x ⨯₃ y ∈ Submodule.span ℝ {n}) :
    P ≤ Submodule.span ℝ {n} ∨ P = axisPlane n := by
  by_cases htor : P ≤ Submodule.span ℝ {n}
  · exact Or.inl htor
  right
  have hnP : n ∉ P := by
    intro hnP
    apply htor
    intro x hx
    have hz : n ⨯₃ x = 0 := eq_zero_of_axis_mem_perp hn
      (hbracket n hnP x hx) (dot_self_cross n x)
    obtain ⟨r,hr⟩ := CompactUnary.exists_smul_of_cross_zero hn hz
    exact Submodule.mem_span_singleton.mpr ⟨r,hr.symm⟩
  have hperp : P ≤ axisPlane n := by
    intro x hx
    have hh := hinv (n ⨯₃ x) (hinv x hx)
    rw [cross_cross_eq_smul_sub_smul'] at hh
    have hs := P.add_mem hh (P.smul_mem (n ⬝ᵥ n) hx)
    rw [sub_add_cancel] at hs
    change n ⬝ᵥ x = 0
    by_contra hnx
    apply hnP
    simpa [smul_smul, inv_mul_cancel₀ hnx] using P.smul_mem (n ⬝ᵥ x)⁻¹ hs
  have hex : ∃ p ∈ P, p ≠ (0 : Vector) := by
    by_contra! hz
    apply htor
    intro p hp
    rw [hz p hp]
    exact Submodule.zero_mem _
  obtain ⟨p,hp,hp0⟩ := hex
  exact le_antisymm hperp (axisPlane_le_of_nonzero P hn hp hp0 (hperp hp) hinv)

/-- The actual matrix Lie algebra supplies both closure hypotheses. -/
theorem hermitianDirections_toral_or_plane (L : LieSubalgebra ℝ UnaryMatrix)
    {n : Vector} (hn : n ≠ 0) (hK : skewDirections L = Submodule.span ℝ {n}) :
    hermitianDirections L ≤ Submodule.span ℝ {n} ∨
      hermitianDirections L = axisPlane n := by
  have hnK : n ∈ skewDirections L := by rw [hK]; exact Submodule.subset_span (by simp)
  apply axis_invariant_toral_or_plane (hermitianDirections L) hn
  · intro x hx; exact skew_cross_hermitian L hnK hx
  · intro x hx y hy; rw [← hK]; exact hermitian_cross_hermitian L hx hy

/-- In the toral branch every matrix is a complex scalar multiple of the
same Hermitian Pauli matrix. This is stronger than an abstract dimension bound. -/
theorem toral_matrix_scalar (L : LieSubalgebra ℝ UnaryMatrix)
    (hstar : AdjointStable L) (htr : ∀ M ∈ L, M.trace = 0)
    {n : Vector} (hK : skewDirections L ≤ Submodule.span ℝ {n})
    (hP : hermitianDirections L ≤ Submodule.span ℝ {n})
    {M : UnaryMatrix} (hM : M ∈ L) : ∃ z : ℂ, M = z • pauli n := by
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_iff_pauli_decomposition L hstar htr M).mp hM
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (hK ha)
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (hP hb)
  refine ⟨(r : ℂ) * Complex.I + (s : ℂ), ?_⟩
  rw [← hr, ← hs, skewPauli_smul, pauli_smul]
  ext i j
  simp [skewPauli, Complex.real_smul, add_mul, mul_assoc]

/-- Toral alternatives really are abelian matrix algebras. -/
theorem toral_matrices_commute (L : LieSubalgebra ℝ UnaryMatrix)
    (hstar : AdjointStable L) (htr : ∀ M ∈ L, M.trace = 0)
    {n : Vector} (hK : skewDirections L ≤ Submodule.span ℝ {n})
    (hP : hermitianDirections L ≤ Submodule.span ℝ {n})
    {M N : UnaryMatrix} (hM : M ∈ L) (hN : N ∈ L) : M * N = N * M := by
  obtain ⟨z,rfl⟩ := toral_matrix_scalar L hstar htr hK hP hM
  obtain ⟨w,rfl⟩ := toral_matrix_scalar L hstar htr hK hP hN
  simp [smul_smul, mul_comm z w]

/-- An exact matrix normal form in the perpendicular-plane branch. -/
theorem plane_matrix_mem_iff (L : LieSubalgebra ℝ UnaryMatrix)
    (hstar : AdjointStable L) (htr : ∀ M ∈ L, M.trace = 0)
    {n : Vector} (hK : skewDirections L = Submodule.span ℝ {n})
    (hP : hermitianDirections L = axisPlane n) (M : UnaryMatrix) :
    M ∈ L ↔ ∃ r : ℝ, ∃ p : Vector, n ⬝ᵥ p = 0 ∧
      M = r • skewPauli n + pauli p := by
  rw [mem_iff_pauli_decomposition L hstar htr M]
  constructor
  · rintro ⟨a,ha,p,hp,hM⟩
    rw [hK] at ha
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp ha
    refine ⟨r,p,?_,?_⟩
    · simpa [hP] using hp
    · simpa [← hr] using hM
  · rintro ⟨r,p,hp,hM⟩
    refine ⟨r • n,?_,p,?_,?_⟩
    · rw [hK]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · simpa [hP] using hp
    · simpa using hM

/-- A unit axis and perpendicular unit direction exhibit the split real sl₂
bracket signs. These identities distinguish this plane branch from compact su₂. -/
theorem split_real_bracket_triple {n p : Vector}
    (hn : n ⬝ᵥ n = 1) (hp : p ⬝ᵥ p = 1) (hnp : n ⬝ᵥ p = 0) :
    ⁅skewPauli n, pauli p⁆ = (-2 : ℝ) • pauli (n ⨯₃ p) ∧
    ⁅skewPauli n, pauli (n ⨯₃ p)⁆ = (2 : ℝ) • pauli p ∧
    ⁅pauli p, pauli (n ⨯₃ p)⁆ = (2 : ℝ) • skewPauli n := by
  have hnp' : p ⬝ᵥ n = 0 := by simpa [dotProduct_comm] using hnp
  refine ⟨skewPauli_lie_pauli n p, ?_, ?_⟩
  · rw [skewPauli_lie_pauli, cross_cross_eq_smul_sub_smul']
    rw [hnp, hn]
    simp only [zero_smul, one_smul, zero_sub]
    rw [show -p = (-1 : ℝ) • p by simp, pauli_smul, smul_smul]
    norm_num
  · rw [pauli_lie_pauli, cross_cross_eq_smul_sub_smul']
    simp [hp, hnp]

/-- The standard y-axis plane model is exactly sl₂(ℝ), inside complex matrices.
This identifies the real form without assuming any special-linear containment. -/
theorem standard_axis_plane_eq_real_tracefree (L : LieSubalgebra ℝ UnaryMatrix)
    (hstar : AdjointStable L) (htr : ∀ M ∈ L, M.trace = 0)
    (hK : skewDirections L = Submodule.span ℝ {![0,1,0]})
    (hP : hermitianDirections L = axisPlane ![0,1,0]) (M : UnaryMatrix) :
    M ∈ L ↔ M.trace = 0 ∧ ∀ i j, (M i j).im = 0 := by
  constructor
  · intro hM
    refine ⟨htr M hM, ?_⟩
    obtain ⟨r,p,hp,rfl⟩ := (plane_matrix_mem_iff L hstar htr hK hP M).mp hM
    have hp1 : p 1 = 0 := by simpa [vec3_dotProduct, vecHead, vecTail] using hp
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [pauli, skewPauli, Complex.real_smul, hp1]
  · rintro ⟨ht,him⟩
    apply (plane_matrix_mem_iff L hstar htr hK hP M).mpr
    refine ⟨(M 0 1).re / 2 - (M 1 0).re / 2,
      ![(M 0 1).re / 2 + (M 1 0).re / 2, 0, (M 0 0).re], ?_, ?_⟩
    · simp
    · have ht' : M 0 0 + M 1 1 = 0 := by
        simpa [Matrix.trace, Fin.sum_univ_two] using ht
      have hre := congrArg Complex.re ht'
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [pauli, skewPauli, Complex.real_smul, him] at * <;> linarith

end AmplitudeNorm.CoherentUnaryLieRecovery
