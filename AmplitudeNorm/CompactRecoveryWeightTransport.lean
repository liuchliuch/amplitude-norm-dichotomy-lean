import AmplitudeNorm.CompactAxisCovariance

/-! Projective nonharmonic boundary alphabets are invariant under semantic
coordinate transport and physical adjoint conjugation. -/
noncomputable section
namespace AmplitudeNorm.CompactRecovery
open CompactAxis ProjectiveGrid Matrix

def conjugateRay (v : ℂ × ℂ) : ℂ × ℂ := (star v.1, star v.2)

@[simp] theorem bracket_conjugateRay (v w : ℂ × ℂ) :
    bracket (conjugateRay v) (conjugateRay w) = star (bracket v w) := by
  simp [bracket, conjugateRay]

theorem distinct_conjugateRay {v w : ℂ × ℂ} (h : DistinctRays v w) :
    DistinctRays (conjugateRay v) (conjugateRay w) := by
  apply (bracket_ne_zero_iff _ _).mp
  rw [bracket_conjugateRay]
  exact star_ne_zero.mpr ((bracket_ne_zero_iff _ _).mpr h)

theorem nonharmonic_conjugateRay (E : Fin 4 → ℂ × ℂ)
    (hd : ∀ i j, i ≠ j → DistinctRays (E i) (E j))
    (hn : ¬ ProjectivelyHarmonic E) :
    ¬ ProjectivelyHarmonic (fun k => conjugateRay (E k)) := by
  intro h
  obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,he⟩ :=
    (projectivelyHarmonic_iff_bracket _ (fun i j h => distinct_conjugateRay (hd i j h))).mp h
  apply hn
  apply (projectivelyHarmonic_iff_bracket E hd).mpr
  refine ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,?_⟩
  simpa only [bracket_conjugateRay, ← star_mul, ← star_add, star_eq_zero, mul_comm] using he

theorem transformWeight_coordinateMap (M : Matrix Bool Bool ℂ) (v : ℂ × ℂ) :
    transformWeight M v = coordinateMap (M.transpose.submatrix finTwoEquiv finTwoEquiv) v := by
  ext <;> simp [transformWeight,coordinateMap,rayEntry,Fintype.sum_bool,finTwoEquiv,add_comm]

theorem transformWeight_comp (M N : Matrix Bool Bool ℂ) (v : ℂ × ℂ) :
    transformWeight M (transformWeight N v) = transformWeight (N*M) v := by
  ext <;> simp [transformWeight,rayEntry,Fintype.sum_bool,Matrix.mul_apply] <;> ring

@[simp] theorem transformWeight_one (v : ℂ × ℂ) :
    transformWeight (1 : Matrix Bool Bool ℂ) v = v := by
  ext <;> simp [transformWeight,rayEntry,Fintype.sum_bool]

theorem transformWeight_cancel (M : Matrix Bool Bool ℂ) (hM : M.conjTranspose*M=1)
    (v : ℂ × ℂ) : transformWeight M (transformWeight M.conjTranspose v) = v := by
  rw [transformWeight_comp,hM,transformWeight_one]

theorem transformWeight_distinct (M : Matrix Bool Bool ℂ) (hM : M.det ≠ 0)
    {v w : ℂ × ℂ} (h : DistinctRays v w) :
    DistinctRays (transformWeight M v) (transformWeight M w) := by
  apply (bracket_ne_zero_iff _ _).mp
  rw [transformWeight_coordinateMap,transformWeight_coordinateMap,bracket_coordinateMap]
  apply mul_ne_zero _ ((bracket_ne_zero_iff _ _).mpr h)
  simpa only [Matrix.det_submatrix_equiv_self,Matrix.det_transpose] using hM

theorem transformWeight_nonharmonic (M : Matrix Bool Bool ℂ) (hM : M.det ≠ 0)
    (E : Fin 4 → ℂ × ℂ) (hd : ∀ i j, i ≠ j → DistinctRays (E i) (E j))
    (hn : ¬ ProjectivelyHarmonic E) :
    ¬ ProjectivelyHarmonic (fun k => transformWeight M (E k)) := by
  simp_rw [transformWeight_coordinateMap]
  intro hh
  apply hn
  apply (projectivelyHarmonic_coordinateMap_iff E hd _ ?_).mp hh
  simpa only [Matrix.det_submatrix_equiv_self,Matrix.det_transpose] using hM

end AmplitudeNorm.CompactRecovery
