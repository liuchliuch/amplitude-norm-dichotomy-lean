import AmplitudeNorm.CompactAxisFourRays
import AmplitudeNorm.CompactUnaryObliqueRays

/-! Actual nonharmonic four-ray certificates from two oblique available
orthogonal bases. All phases and nonzero normalization factors are retained. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open ProjectiveGrid CompactUnary CompactGHZ Matrix CompactAxis

theorem coordinateMap_vectorRay (M : QubitMatrix) (v : Fin 2 → ℂ) :
    coordinateMap M (vectorRay v) = vectorRay (M.mulVec v) := by
  ext <;> simp [coordinateMap,vectorRay,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- Two nonparallel, non-MUB orthogonal bases are four distinct nonharmonic
projective points, with no normalization or phase convention imposed. -/
theorem oblique_orthogonal_bases_nonharmonic (a a' b b' : Fin 2 → ℂ)
    (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0)
    (haa' : star (a 0)*a' 0 + star (a 1)*a' 1 = 0)
    (hbb' : star (b 0)*b' 0 + star (b 1)*b' 1 = 0)
    (hba : bloch (vectorRay b) ≠ bloch (vectorRay a))
    (hba' : bloch (vectorRay b) ≠ -bloch (vectorRay a))
    (hobl : bloch (vectorRay a) ⬝ᵥ bloch (vectorRay b) ≠ 0) :
    let E : Fin 4 → ℂ × ℂ := ![vectorRay a,vectorRay a',vectorRay b,vectorRay b']
    (∀ i j, i ≠ j → DistinctRays (E i) (E j)) ∧ ¬ ProjectivelyHarmonic E := by
  let E : Fin 4 → ℂ × ℂ := ![vectorRay a,vectorRay a',vectorRay b,vectorRay b']
  change (∀ i j, i ≠ j → DistinctRays (E i) (E j)) ∧ ¬ ProjectivelyHarmonic E
  obtain ⟨F,d,hF,hd,hFa⟩ := nonzero_vector_to_axis a ha
  have hFn (v : Fin 2 → ℂ) (hv : v ≠ 0) : NonzeroRay (vectorRay (F.mulVec v)) :=
    (vectorRay_nonzero_iff _).mpr (unitary_mulVec_nonzero F hF v hv)
  have hdet : F.det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det hF.1
    rw [Matrix.det_mul,Matrix.det_one,hz,mul_zero] at he
    exact zero_ne_one he
  have hFaB : bloch (vectorRay (F.mulVec a)) = blochZ := by
    rw [hFa]
    exact bloch_second_zero d hd
  have hdot := unitary_bloch_dot F hF a b ha hb
  rw [hFaB] at hdot
  have hBa := bloch_unit _ ((vectorRay_nonzero_iff _).mpr ha)
  have hBb := bloch_unit _ ((vectorRay_nonzero_iff _).mpr hb)
  have hc : F.mulVec b 0 ≠ 0 := by
    intro hz
    have h1 : F.mulVec b 1 ≠ 0 := (hFn b hb).resolve_left (not_not.mpr hz)
    have hB : bloch (vectorRay (F.mulVec b)) = -blochZ := by
      change bloch (F.mulVec b 0,F.mulVec b 1) = _
      rw [hz]
      exact bloch_first_zero _ h1
    apply hba'
    apply unitBloch_dot_neg_one hBa hBb
    rw [← hdot,hB,dotProduct_neg]
    simpa using congrArg Neg.neg (show blochZ ⬝ᵥ blochZ = 1 from blochZ_unit)
  have he : F.mulVec b 1 ≠ 0 := by
    intro hz
    have hB : bloch (vectorRay (F.mulVec b)) = blochZ := by
      change bloch (F.mulVec b 0,F.mulVec b 1) = _
      rw [hz]
      exact bloch_second_zero _ hc
    apply hba
    apply Eq.symm
    apply unitBloch_dot_one hBa hBb
    rw [← hdot,hB]
    exact blochZ_unit
  have hce : ‖F.mulVec b 0‖ ^ 2 ≠ ‖F.mulVec b 1‖ ^ 2 := by
    intro hz
    have hn : Complex.normSq (F.mulVec b 0) = Complex.normSq (F.mulVec b 1) := by
      simpa only [Complex.normSq_eq_norm_sq] using hz
    apply hobl
    rw [← hdot]
    simp [bloch,blochNumerator,blochZ,vectorRay,hn]
  have hFa'0 : F.mulVec a' 0 = 0 := by
    have hi := unitary_inner_pair F hF a a'
    rw [haa'] at hi
    simpa [hFa,hd] using hi
  have hFb' := unitary_inner_pair F hF b b'
  rw [hbb'] at hFb'
  let C := orthogonalPairFourRays (F.mulVec b 0) (F.mulVec b 1)
  let E' : Fin 4 → ℂ × ℂ := fun k => coordinateMap F (E k)
  have hCn : ∀ k, NonzeroRay (C k) := orthogonalPairFourRays_nonzero _ _ hc he
  have hEn : ∀ k, NonzeroRay (E' k) := by
    intro k
    fin_cases k
    · change NonzeroRay (coordinateMap F (vectorRay a))
      rw [coordinateMap_vectorRay]
      exact hFn a ha
    · change NonzeroRay (coordinateMap F (vectorRay a'))
      rw [coordinateMap_vectorRay]
      exact hFn a' ha'
    · change NonzeroRay (coordinateMap F (vectorRay b))
      rw [coordinateMap_vectorRay]
      exact hFn b hb
    · change NonzeroRay (coordinateMap F (vectorRay b'))
      rw [coordinateMap_vectorRay]
      exact hFn b' hb'
  have hsame : ∀ k, bracket (C k) (E' k) = 0 := by
    intro k
    fin_cases k
    · change bracket (1,0) (coordinateMap F (vectorRay a)) = 0
      rw [coordinateMap_vectorRay, hFa]
      simp [vectorRay, bracket]
    · change bracket (0,1) (coordinateMap F (vectorRay a')) = 0
      rw [coordinateMap_vectorRay]
      simp [vectorRay, bracket, hFa'0]
    · change bracket (vectorRay (F.mulVec b)) (coordinateMap F (vectorRay b)) = 0
      rw [coordinateMap_vectorRay]
      simp [bracket]
    · change bracket (-star (F.mulVec b 1),star (F.mulVec b 0))
        (coordinateMap F (vectorRay b')) = 0
      rw [coordinateMap_vectorRay]
      dsimp only [bracket,vectorRay]
      linear_combination -hFb'
  have hCd := orthogonalPairFourRays_distinct _ _ hc he
  have hEd : ∀ i j, i ≠ j → DistinctRays (E' i) (E' j) := by
    intro i j hij
    exact distinctRays_of_same_rays (C i) (C j) (E' i) (E' j)
      (hCn i) (hCn j) (hEn i) (hEn j) (hsame i) (hsame j) (hCd i j hij)
  have hE : ∀ i j, i ≠ j → DistinctRays (E i) (E j) := by
    intro i j hij
    apply (bracket_ne_zero_iff _ _).mp
    intro hz
    apply (bracket_ne_zero_iff _ _).mpr (hEd i j hij)
    change bracket (coordinateMap F (E i)) (coordinateMap F (E j)) = 0
    rw [bracket_coordinateMap,hz,mul_zero]
  have hnh : ¬ ProjectivelyHarmonic E' := by
    intro hh
    exact orthogonalPairFourRays_nonharmonic _ _ hc he hce
      ((projectivelyHarmonic_same_rays_iff C E' hCn hEn hsame).mpr hh)
  refine ⟨hE,?_⟩
  intro hh
  exact hnh ((projectivelyHarmonic_coordinateMap_iff E hE F hdet).mpr hh)

end AmplitudeNorm.CompactRecovery
