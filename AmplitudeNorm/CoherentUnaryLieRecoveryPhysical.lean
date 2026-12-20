import AmplitudeNorm.CoherentUnaryLieRecoveryClassification
import AmplitudeNorm.PhysicalTensorFlows
import AmplitudeNorm.RealComplexControlIntegration
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The classification applied to the actual forward physical unary closure.
Adjoint stability is proved from existing physical dagger approximation, rather
than imposed as a new physical hypothesis. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume PhysicalFlowClosure PhysicalRestrictionClosure ClosedSubgroupLie
open scoped Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable local instance : NormedAlgebra ℚ UnaryMatrix := NormedAlgebra.restrictScalars ℚ ℂ UnaryMatrix
noncomputable local instance : NormedAlgebra ℚ (QMatrix 1) := NormedAlgebra.restrictScalars ℚ ℂ (QMatrix 1)

/-- Explicit index identification between two coordinates and one physical wire. -/
def unaryIndex : Fin 2 ≃ Bits 1 where
  toFun i := fun _ => finTwoEquiv i
  invFun x := finTwoEquiv.symm (x 0)
  left_inv i := by simp
  right_inv x := by ext j; have hj : j = 0 := Subsingleton.elim _ _; simp [hj]

def unaryToPhysical : UnaryMatrix ≃ₐ[ℝ] QMatrix 1 := Matrix.reindexAlgEquiv ℝ ℂ unaryIndex

@[simp] theorem unaryToPhysical_adjoint (M : UnaryMatrix) :
    unaryToPhysical M.conjTranspose = (unaryToPhysical M).conjTranspose := by
  rfl

theorem continuous_unaryToPhysical : Continuous unaryToPhysical := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun M : UnaryMatrix => M (unaryIndex.symm i) (unaryIndex.symm j))
  exact (continuous_apply _).comp (continuous_apply _)

/-- Trace-zero restriction of any actual real matrix Lie algebra. -/
def tracefreeLie (L : LieSubalgebra ℝ UnaryMatrix) : LieSubalgebra ℝ UnaryMatrix where
  carrier := {M | M ∈ L ∧ M.trace = 0}
  zero_mem' := by simp
  add_mem' := by intro A B hA hB; exact ⟨L.add_mem hA.1 hB.1, by simp [hA.2,hB.2]⟩
  smul_mem' := by intro r A hA; exact ⟨L.smul_mem r hA.1, by simp [hA.2]⟩
  lie_mem' := by
    intro A B hA hB
    refine ⟨L.lie_mem hA.1 hB.1, ?_⟩
    change (A * B - B * A).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

@[simp] theorem mem_tracefreeLie (L : LieSubalgebra ℝ UnaryMatrix) (M : UnaryMatrix) :
    M ∈ tracefreeLie L ↔ M ∈ L ∧ M.trace = 0 := Iff.rfl

/-- The actual physical unary Lie algebra, restricted to trace zero. -/
def physicalUnaryLie (G : Library) : LieSubalgebra ℝ UnaryMatrix :=
  tracefreeLie ((physicalLie G 1).comap unaryToPhysical.toLieEquiv.toLieHom)

@[simp] theorem mem_physicalUnaryLie (G : Library) (M : UnaryMatrix) :
    M ∈ physicalUnaryLie G ↔ unaryToPhysical M ∈ physicalLie G 1 ∧ M.trace = 0 := Iff.rfl

/-- Physical adjoint stability needs no coherence, control, or extra group premise. -/
theorem physicalUnaryLie_adjoint_stable (G : Library) : AdjointStable (physicalUnaryLie G) := by
  intro M hM
  constructor
  · change unaryToPhysical M.conjTranspose ∈ physicalLie G 1
    rw [unaryToPhysical_adjoint]
    exact PhysicalTensorFlows.adjoint_generator hM.1
  · simp [Matrix.trace_conjTranspose, hM.2]

theorem physicalUnaryLie_tracefree (G : Library) : ∀ M ∈ physicalUnaryLie G, M.trace = 0 :=
  fun _ h => h.2

/-- The actual reversible unary closure, in the same two-coordinate chart. -/
def physicalUnaryClosure (G : Library) : Submonoid UnaryMatrix :=
  (physicalClosure G 1).comap unaryToPhysical.toAlgHom.toMonoidHom

def physicalUnaryGroup (G : Library) : Subgroup UnaryMatrixˣ :=
  reversibleCore (physicalUnaryClosure G)

theorem isClosed_physicalUnaryClosure (G : Library) :
    IsClosed (physicalUnaryClosure G : Set UnaryMatrix) :=
  isClosed_closure.preimage continuous_unaryToPhysical

theorem isClosed_physicalUnaryGroup (G : Library) :
    IsClosed (physicalUnaryGroup G : Set UnaryMatrixˣ) :=
  isClosed_reversibleCore _ (isClosed_physicalUnaryClosure G)

/-- Reindexing preserves the analytic exponential, not merely formal words. -/
theorem unaryToPhysical_exp (M : UnaryMatrix) :
    unaryToPhysical (NormedSpace.exp M) = NormedSpace.exp (unaryToPhysical M) :=
  NormedSpace.map_exp unaryToPhysical.toRingEquiv.toRingHom continuous_unaryToPhysical M

/-- Exact agreement with the Lie algebra of the genuine reversible physical group. -/
theorem physicalUnaryLie_iff_closedGroup (G : Library) (M : UnaryMatrix) :
    M ∈ physicalUnaryLie G ↔
      M ∈ closedMatrixLieSubalgebra (physicalUnaryGroup G) (isClosed_physicalUnaryGroup G) ∧
      M.trace = 0 := by
  rw [mem_physicalUnaryLie]
  have he : M ∈ closedMatrixLieSubalgebra (physicalUnaryGroup G) (isClosed_physicalUnaryGroup G) ↔
      unaryToPhysical M ∈ physicalLie G 1 := by
    change M ∈ closedUnitsLieSubalgebra (reversibleCore (physicalUnaryClosure G)) _ ↔ _
    rw [reversible_generator_iff _ (isClosed_physicalUnaryClosure G)]
    change (∀ t : ℝ, unaryToPhysical (NormedSpace.exp (t • M)) ∈ physicalClosure G 1) ↔ _
    simp only [unaryToPhysical_exp, map_smul]
    rfl
  rw [he]

/-- The four-way classification now applies unconditionally to the actual
tracefree physical unary Lie algebra. No new adjoint-stability premise is present. -/
theorem physicalUnaryLie_classification (G : Library) :
    MatrixToral (physicalUnaryLie G) ∨
    (∀ M : UnaryMatrix, M ∈ physicalUnaryLie G ↔ M.trace = 0 ∧ M.conjTranspose = -M) ∨
    UnitaryRealForm (physicalUnaryLie G) ∨
    (∀ M : UnaryMatrix, M ∈ physicalUnaryLie G ↔ M.trace = 0) :=
  adjoint_stable_tracefree_classification _ (physicalUnaryLie_adjoint_stable G)
    (physicalUnaryLie_tracefree G)

/-- The full complex Lie branch integrates to actual SL(2,C) containment. -/
theorem physicalUnary_complex_SL (G : Library)
    (hfull : ∀ M : UnaryMatrix, M.trace = 0 → M ∈ physicalUnaryLie G) :
    (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin 2) ℂ →* UnaryMatrixˣ).range ≤
      physicalUnaryGroup G := by
  apply PhysicalControlIntegration.complex_sl_le_of_units _ (isClosed_physicalUnaryGroup G)
  · intro i j hij
    exact ((physicalUnaryLie_iff_closedGroup G _).mp (hfull _ (by
      fin_cases i <;> fin_cases j <;> simp_all [Matrix.trace, Fin.sum_univ_two, Matrix.single_apply]))).1
  · intro i j hij
    exact ((physicalUnaryLie_iff_closedGroup G _).mp (hfull _ (by
      fin_cases i <;> fin_cases j <;> simp_all [Matrix.trace, Fin.sum_univ_two, Matrix.single_apply]))).1

/-- Every genuinely reversible physical unary element normalizes the actual
tracefree physical Lie algebra. This is derived from physical closure semantics. -/
theorem physicalUnaryLie_normalized (G : Library) (U : UnaryMatrixˣ)
    (hU : U ∈ physicalUnaryGroup G) {M : UnaryMatrix} (hM : M ∈ physicalUnaryLie G) :
    unaryConj U M ∈ physicalUnaryLie G := by
  let V : (QMatrix 1)ˣ := Units.map unaryToPhysical.toAlgHom.toMonoidHom U
  constructor
  · change unaryToPhysical (unaryConj U M) ∈ physicalLie G 1
    have hv : (V : QMatrix 1) ∈ physicalClosure G 1 := hU.1
    have hi : (↑(V⁻¹) : QMatrix 1) ∈ physicalClosure G 1 := hU.2
    have hh := unit_conjugate_generator V hv hi hM.1
    change unaryToPhysical (U : UnaryMatrix) * unaryToPhysical M *
      unaryToPhysical (↑(U⁻¹) : UnaryMatrix) ∈ physicalLie G 1 at hh
    simpa only [unaryConj, map_mul] using hh
  · change (unaryConj U M).trace = 0
    unfold unaryConj
    rw [Matrix.trace_mul_cycle, Units.inv_mul, one_mul]
    exact hM.2

/-- A conjugate real-form branch integrates to a conjugate copy of SL(2,R)
inside the actual reversible group. The unitary coordinate change is not claimed
to be an available physical gate. -/
theorem physicalUnary_real_SL (G : Library) (hreal : UnitaryRealForm (physicalUnaryLie G)) :
    ∃ u : UnaryMatrixˣ, (u : UnaryMatrix).conjTranspose * (u : UnaryMatrix) = 1 ∧
      ((MulAut.conj u).toMonoidHom.comp
        (RealComplexControlIntegration.realSLtoComplexGL (ι := Fin 2))).range ≤
          physicalUnaryGroup G := by
  obtain ⟨U,hUl,hUr,hreal⟩ := hreal
  let u : UnaryMatrixˣ := ⟨U.conjTranspose,U,hUl,hUr⟩
  refine ⟨u, ?_, ?_⟩
  · simpa [u] using hUr
  apply SpecialLinearGeneration.range_le_of_transvections
  intro i j hij t
  let E : UnaryMatrix := Matrix.single i j (t : ℂ)
  let X : UnaryMatrix := U.conjTranspose * E * U
  have hE : E.trace = 0 := Matrix.trace_single_eq_of_ne i j (t : ℂ) hij
  have hX : X ∈ physicalUnaryLie G := by
    apply (hreal X).mpr
    constructor
    · dsimp [X]
      rw [Matrix.trace_mul_cycle, hUr, one_mul]
      exact hE
    · have he : U * X * U.conjTranspose = E := by
        dsimp [X]
        have hc (N : UnaryMatrix) : U * (U.conjTranspose * N) = N := by
          rw [← mul_assoc,hUr,one_mul]
        simp [mul_assoc,hc,hUr]
      rw [he]
      intro a b
      simp only [E, Matrix.single_apply]
      split_ifs <;> simp
  obtain ⟨v,hv,he⟩ := (mem_closedMatrixLieSubalgebra_iff _ (isClosed_physicalUnaryGroup G) X).mp
    ((physicalUnaryLie_iff_closedGroup G X).mp hX).1 1
  have hve : v = ((MulAut.conj u).toMonoidHom.comp
      RealComplexControlIntegration.realSLtoComplexGL) (Matrix.SpecialLinearGroup.transvection hij t) := by
    apply Units.ext
    rw [he,one_smul]
    change NormedSpace.exp ((u : UnaryMatrix) * E * (↑(u⁻¹) : UnaryMatrix)) = _
    rw [NormedSpace.exp_units_conj, SpecialLinearGeneration.exp_single hij]
    change (u : UnaryMatrix) * (1 + Matrix.single i j (t : ℂ)) * (↑(u⁻¹) : UnaryMatrix) = _
    congr 2
    ext a b
    simp [RealComplexControlIntegration.realSLtoComplexGL, Matrix.SpecialLinearGroup.toGL,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.map_apply,Matrix.single_apply,Matrix.one_apply]
    split_ifs <;> simp
  simpa [hve] using hv

/-- Scalar directions are actual physical generators because projective closure
already contains every nonzero scalar identity. -/
theorem physical_scalar_generator (G : Library) (c : ℂ) :
    c • (1 : QMatrix 1) ∈ physicalLie G 1 := by
  intro t
  have he : NormedSpace.exp (t • (c • (1 : QMatrix 1))) =
      NormedSpace.exp ((t : ℂ) * c) • (1 : QMatrix 1) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    simpa [Algebra.algebraMap_eq_smul_one] using
      (NormedSpace.algebraMap_exp_comm (𝔸 := QMatrix 1) ((t : ℂ) * c)).symm
  rw [he]
  exact PhysicalTensorFlows.smul_mem_closure _ (NormedSpace.isUnit_exp _).ne_zero
    (physicalClosure G 1).one_mem

/-- Removing the scalar trace part remains physically infinitesimally available.
Thus the tracefree restriction represents the true projective infinitesimal part. -/
theorem physical_tracefree_part (G : Library) {M : UnaryMatrix}
    (hM : unaryToPhysical M ∈ physicalLie G 1) :
    M - (M.trace / 2) • (1 : UnaryMatrix) ∈ physicalUnaryLie G := by
  constructor
  · change unaryToPhysical (M - (M.trace / 2) • (1 : UnaryMatrix)) ∈ physicalLie G 1
    rw [map_sub]
    have he : unaryToPhysical ((M.trace / 2) • (1 : UnaryMatrix)) =
        (M.trace / 2) • (1 : QMatrix 1) := by
      change (M.trace / 2) • unaryToPhysical 1 = _
      rw [map_one]
    rw [he]
    exact (physicalLie G 1).sub_mem hM (physical_scalar_generator G _)
  · simp [Matrix.trace_sub, Matrix.trace_smul]

end AmplitudeNorm.CoherentUnaryLieRecovery
