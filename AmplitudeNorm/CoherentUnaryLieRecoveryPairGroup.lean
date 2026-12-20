import AmplitudeNorm.CoherentUnaryLieRecoveryPairRigidity

/-! A group preserving a nonorthogonal ray pair has at most two projective
elements when it is adjoint closed. An infinite nonconstant reversible pencil
therefore forces any invariant two-ray pair to be orthogonal. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume

def FixesVectorPair (M : UnaryMatrix) (v w : Fin 2 → ℂ) : Prop :=
  ∃ a b : ℂ, M *ᵥ v = a • v ∧ M *ᵥ w = b • w

def SwapsVectorPair (M : UnaryMatrix) (v w : Fin 2 → ℂ) : Prop :=
  ∃ a b : ℂ, M *ᵥ v = a • w ∧ M *ᵥ w = b • v

def PreservesVectorPair (M : UnaryMatrix) (v w : Fin 2 → ℂ) : Prop :=
  FixesVectorPair M v w ∨ SwapsVectorPair M v w

theorem scalar_of_equal_eigenvalues (M : UnaryMatrix) (v w : Fin 2 → ℂ)
    (hd : v 0 * w 1 ≠ w 0 * v 1) (a : ℂ)
    (hv : M *ᵥ v = a • v) (hw : M *ᵥ w = a • w) : M = a • 1 := by
  apply sub_eq_zero.mp
  apply matrix_zero_of_two_vectors _ v w hd
  · simp [Matrix.sub_mulVec,Matrix.smul_mulVec,hv]
  · simp [Matrix.sub_mulVec,Matrix.smul_mulVec,hw]

theorem scalar_of_fixed_nonorthogonal_pair (H : Subgroup UnaryMatrixˣ)
    (hstar : ∀ U ∈ H, ∃ V ∈ H, (V : UnaryMatrix) = (U : UnaryMatrix).conjTranspose)
    (v w : Fin 2 → ℂ) (hv : v ≠ 0) (hd : v 0 * w 1 ≠ w 0 * v 1)
    (hpair : ∀ U ∈ H, PreservesVectorPair (U : UnaryMatrix) v w)
    (hnonorth : vectorPair v w ≠ 0) (U : UnaryMatrixˣ) (hU : U ∈ H)
    (hfix : FixesVectorPair (U : UnaryMatrix) v w) :
    ∃ c : ℂ, (U : UnaryMatrix) = c • 1 := by
  obtain ⟨a,b,ha,hb⟩ := hfix
  have hab : a = b := by
    by_contra hab
    obtain ⟨V,hV,hVe⟩ := hstar U hU
    have hh := hpair V hV
    rw [hVe] at hh
    exact hnonorth (two_ray_adjoint_rigidity_without_trace U (Units.ne_zero U)
      v w hv hd a b hab ha hb hh)
  exact ⟨a,scalar_of_equal_eigenvalues U v w hd a ha (hab ▸ hb)⟩

/-- Inverting an eigenray transport, including a swapped ray. -/
theorem inverse_mulVec_of_transport (U : UnaryMatrixˣ) {v w : Fin 2 → ℂ}
    (hv : v ≠ 0) (c : ℂ) (h : (U : UnaryMatrix) *ᵥ v = c • w) :
    (↑(U⁻¹) : UnaryMatrix) *ᵥ w = c⁻¹ • v := by
  have hc : c ≠ 0 := by
    intro hz
    exact unit_mulVec_ne_zero U hv (by simpa [hz] using h)
  have hh := congrArg (fun x => (↑(U⁻¹) : UnaryMatrix) *ᵥ x) h
  simp only [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec,Matrix.mulVec_smul] at hh
  have hhh := congrArg (fun x : Fin 2 → ℂ => c⁻¹ • x) hh
  simpa [smul_smul,inv_mul_cancel₀ hc] using hhh.symm

theorem quotient_fixes_of_same_pair_pattern (U V : UnaryMatrixˣ)
    (v w : Fin 2 → ℂ) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : (FixesVectorPair (U : UnaryMatrix) v w ∧ FixesVectorPair (V : UnaryMatrix) v w) ∨
      (SwapsVectorPair (U : UnaryMatrix) v w ∧ SwapsVectorPair (V : UnaryMatrix) v w)) :
    FixesVectorPair (↑(U * V⁻¹) : UnaryMatrix) v w := by
  rcases h with ⟨⟨a,b,ha,hb⟩,⟨c,d,hc,hd⟩⟩ | ⟨⟨a,b,ha,hb⟩,⟨c,d,hc,hd⟩⟩
  · refine ⟨c⁻¹*a,d⁻¹*b,?_,?_⟩
    · simp only [Units.val_mul,← Matrix.mulVec_mulVec,inverse_mulVec_of_transport V hv c hc,
        Matrix.mulVec_smul,ha,smul_smul]
    · simp only [Units.val_mul,← Matrix.mulVec_mulVec,inverse_mulVec_of_transport V hw d hd,
        Matrix.mulVec_smul,hb,smul_smul]
  · refine ⟨d⁻¹*b,c⁻¹*a,?_,?_⟩
    · simp only [Units.val_mul,← Matrix.mulVec_mulVec,inverse_mulVec_of_transport V hw d hd,
        Matrix.mulVec_smul,hb,smul_smul]
    · simp only [Units.val_mul,← Matrix.mulVec_mulVec,inverse_mulVec_of_transport V hv c hc,
        Matrix.mulVec_smul,ha,smul_smul]

/-- A projectively injective infinite physical pencil rules out a nonorthogonal
invariant pair. Adjoint closure is supplied here by the actual physical group. -/
theorem invariant_pair_orthogonal_of_infinite_physical_pencil (G : Library)
    (A : UnaryMatrixˣ) (B : UnaryMatrix)
    (hnonconstant : ¬ ∃ c : ℂ, B = c • (A : UnaryMatrix))
    (T : Set ℂ) (hT : T.Infinite) (u : T → UnaryMatrixˣ)
    (hu : ∀ z : T, (u z : UnaryMatrix) = (A : UnaryMatrix) + (z : ℂ) • B)
    (huH : ∀ z : T, u z ∈ physicalUnaryGroup G)
    (v w : Fin 2 → ℂ) (hv : v ≠ 0) (hw : w ≠ 0)
    (hd : v 0 * w 1 ≠ w 0 * v 1)
    (hpair : ∀ U ∈ physicalUnaryGroup G, PreservesVectorPair (U : UnaryMatrix) v w) :
    vectorPair v w = 0 := by
  classical
  by_contra hnonorth
  letI : Infinite T := hT.to_subtype
  let f : T → Bool := fun z => decide (FixesVectorPair (u z : UnaryMatrix) v w)
  have hf : Function.Injective f := by
    intro z t he
    have hsame : (FixesVectorPair (u z : UnaryMatrix) v w ∧ FixesVectorPair (u t : UnaryMatrix) v w) ∨
        (SwapsVectorPair (u z : UnaryMatrix) v w ∧ SwapsVectorPair (u t : UnaryMatrix) v w) := by
      have he' : FixesVectorPair (u z : UnaryMatrix) v w ↔ FixesVectorPair (u t : UnaryMatrix) v w :=
        by
          change decide (FixesVectorPair (u z : UnaryMatrix) v w) =
            decide (FixesVectorPair (u t : UnaryMatrix) v w) at he
          simpa only [decide_eq_decide] using he
      by_cases hz : FixesVectorPair (u z : UnaryMatrix) v w
      · exact Or.inl ⟨hz,he'.mp hz⟩
      · exact Or.inr ⟨(hpair _ (huH z)).resolve_left hz,
          (hpair _ (huH t)).resolve_left (fun ht => hz (he'.mpr ht))⟩
    have hfix := quotient_fixes_of_same_pair_pattern (u z) (u t) v w hv hw hsame
    obtain ⟨c,hc⟩ := scalar_of_fixed_nonorthogonal_pair (physicalUnaryGroup G)
      (physicalUnaryGroup_adjoint G) v w hv hd hpair hnonorth (u z * (u t)⁻¹)
      ((physicalUnaryGroup G).mul_mem (huH z) ((physicalUnaryGroup G).inv_mem (huH t))) hfix
    have hh := congrArg (fun M : UnaryMatrix => M * (u t : UnaryMatrix)) hc
    simp only [Units.val_mul,mul_assoc,Units.inv_mul,mul_one,Matrix.smul_mul,one_mul] at hh
    rw [hu z,hu t] at hh
    exact Subtype.ext (pencil_projectively_injective A B hnonconstant hh)
  letI : Finite T := Finite.of_injective f hf
  exact Infinite.false (inferInstance : Infinite T)

end AmplitudeNorm.CoherentUnaryLieRecovery
