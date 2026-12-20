import AmplitudeNorm.CoherentUnaryLieRecoveryPairGroup

/-! A singleton invariant ray in an adjoint-closed group automatically has a
common invariant orthogonal companion. No positivity or reversible filter is
needed. -/
noncomputable section
namespace AmplitudeNorm.CoherentUnaryLieRecovery
open Matrix CoherentUnaryLieResume

theorem exists_smul_of_collinear {s t : Fin 2 → ℂ} (ht : t ≠ 0)
    (he : s 0 * t 1 = t 0 * s 1) : ∃ c : ℂ, s = c • t := by
  by_cases ht0 : t 0 = 0
  · have ht1 : t 1 ≠ 0 := by
      intro hz; apply ht; ext i; fin_cases i <;> simp [ht0,hz]
    have hs0 : s 0 = 0 := (mul_eq_zero.mp (by simpa [ht0] using he)).resolve_right ht1
    refine ⟨s 1 / t 1,?_⟩
    ext i; fin_cases i <;> simp [ht0,hs0,div_mul_cancel₀ _ ht1]
  · refine ⟨s 0 / t 0,?_⟩
    ext i; fin_cases i
    · simp [div_mul_cancel₀ _ ht0]
    · change s 1 = (s 0 / t 0) * t 1
      apply (mul_left_cancel₀ ht0)
      field_simp
      linear_combination -he

def orthogonalVector (v : Fin 2 → ℂ) : Fin 2 → ℂ := ![-star (v 1),star (v 0)]

theorem orthogonalVector_ne_zero {v : Fin 2 → ℂ} (hv : v ≠ 0) : orthogonalVector v ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [orthogonalVector] at h0 h1
  apply hv
  ext i; fin_cases i <;> simp [h0,h1]

@[simp] theorem vectorPair_orthogonalVector (v : Fin 2 → ℂ) :
    vectorPair v (orthogonalVector v) = 0 := by
  simp [vectorPair,orthogonalVector]; ring

theorem orthogonalVector_distinct {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    v 0 * orthogonalVector v 1 ≠ orthogonalVector v 0 * v 1 := by
  intro h
  apply vectorPair_self_ne_zero hv
  dsimp [orthogonalVector] at h
  dsimp [vectorPair]
  linear_combination h

theorem exists_smul_orthogonalVector {v x : Fin 2 → ℂ} (hv : v ≠ 0)
    (hx : vectorPair v x = 0) : ∃ c : ℂ, x = c • orthogonalVector v := by
  apply exists_smul_of_collinear (orthogonalVector_ne_zero hv)
  dsimp [vectorPair] at hx
  dsimp [orthogonalVector]
  linear_combination hx

/-- Adjoint stability alone upgrades a common fixed ray to a common fixed
orthogonal pair. This is the singleton finite-orbit case in the paper. -/
theorem singleton_adjoint_invariant_orthogonal_pair (H : Subgroup UnaryMatrixˣ)
    (hstar : ∀ U ∈ H, ∃ V ∈ H, (V : UnaryMatrix) = (U : UnaryMatrix).conjTranspose)
    (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hfix : ∀ U ∈ H, ∃ a : ℂ, (U : UnaryMatrix) *ᵥ v = a • v) :
    ∀ U ∈ H, FixesVectorPair (U : UnaryMatrix) v (orthogonalVector v) := by
  intro U hU
  obtain ⟨a,ha⟩ := hfix U hU
  obtain ⟨V,hV,hVe⟩ := hstar U hU
  obtain ⟨b,hb⟩ := hfix V hV
  rw [hVe] at hb
  have hh := vectorPair_adjoint (U : UnaryMatrix).conjTranspose v (orthogonalVector v)
  rw [Matrix.conjTranspose_conjTranspose,hb,vectorPair_smul_left,
    vectorPair_orthogonalVector,mul_zero] at hh
  obtain ⟨c,hc⟩ := exists_smul_orthogonalVector hv hh.symm
  exact ⟨a,c,ha,hc⟩

/-- Actual physical singleton-orbit interface. Its orthogonal companion is
explicit and adjoint closure is proved internally. -/
theorem physical_singleton_orthogonal_pair (G : Library) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hfix : ∀ U ∈ physicalUnaryGroup G, vectorChart ((U : UnaryMatrix) *ᵥ v) = vectorChart v) :
    ∀ U ∈ physicalUnaryGroup G, FixesVectorPair (U : UnaryMatrix) v (orthogonalVector v) := by
  apply singleton_adjoint_invariant_orthogonal_pair _ (physicalUnaryGroup_adjoint G) v hv
  intro U hU
  apply exists_smul_of_collinear hv
  by_contra hd
  exact ProjectiveGrid.chart_ne_of_distinct
    (((U : UnaryMatrix) *ᵥ v) 0,((U : UnaryMatrix) *ᵥ v) 1) (v 0,v 1) hd (hfix U hU)

end AmplitudeNorm.CoherentUnaryLieRecovery
