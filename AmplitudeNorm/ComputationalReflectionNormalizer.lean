import AmplitudeNorm.PauliConjugationExtraction

/-! Recover a local X generator from an actual two-rail X image with an idle
spectator, then finish the literal bidirectional Clifford normalizer. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflectionNormalizer
open CircuitUnitarity CliffordPlacement PauliCentralizer PauliAlgebra PauliGeneratorClosure
variable {m n : ℕ}

theorem outside_single (p : Fin m ↪ Fin n) (j : Fin n) (hj : j ∉ Set.range p) :
    outsideBits p (singleBit j)=singleBit j := by
  classical
  funext i
  by_cases hi : i ∈ Set.range p
  · have hij : i ≠ j := by intro h; exact hj (h ▸ hi)
    simp [outsideBits,hi,singleBit,hij]
  · simp [outsideBits,hi]

theorem conjugate_with_idle (p : Fin m ↪ Fin n) (U : QMatrix m) (a : Bits m) (b : Bits n) :
    liftMatrix p U * (X (extendBits p a)*X (outsideBits p b)) * (liftMatrix p U).conjTranspose =
      liftMatrix p (U*X a*U.conjTranspose)*X (outsideBits p b) := by
  rw [← lift_X, ← lift_star]
  calc
    _ = liftMatrix p U * liftMatrix p (X a) *
        (X (outsideBits p b)*liftMatrix p U.conjTranspose) := by noncomm_ring
    _ = _ := by
      rw [outside_X_commute]
      simp only [lift_mul,Matrix.mul_assoc]

theorem extract_local_X (p : Fin m ↪ Fin n) (U : QMatrix m) (a : Bits m) (b : Bits n)
    (h : IsPauli (liftMatrix p U * (X (extendBits p a)*X (outsideBits p b)) *
      (liftMatrix p U).conjTranspose)) : IsPauli (U*X a*U.conjTranspose) := by
  rw [conjugate_with_idle] at h
  exact PauliPlacementRestriction.isPauli_of_lift_mul p _ _ (X_isPauli _) h

theorem extract_single_X (p : Fin m ↪ Fin n) (U : QMatrix m) (i : Fin m) (j : Fin n)
    (hj : j ∉ Set.range p)
    (h : IsPauli (liftMatrix p U * (X (extendBits p (singleBit i))*X (singleBit j)) *
      (liftMatrix p U).conjTranspose)) : IsPauli (U*X (singleBit i)*U.conjTranspose) := by
  apply extract_local_X p U (singleBit i) (singleBit j)
  simpa only [outside_single p j hj] using h

/-- The concrete pair-X premise is only a local interface; actual reflection
products supply it in the computational rigidity proof. -/
theorem isClifford_of_pair_images (U : QMatrix m)
    (hUl : U.conjTranspose*U=1) (hUr : U*U.conjTranspose=1)
    (hZ : ∀i, IsPauli (U*Z (singleBit i)*U.conjTranspose))
    (hpair : ∀ i : Fin m, ∃ n, ∃ p : Fin m ↪ Fin n, ∃ j : Fin n,
      j ∉ Set.range p ∧ IsPauli (liftMatrix p U *
        (X (extendBits p (singleBit i))*X (singleBit j)) * (liftMatrix p U).conjTranspose)) :
    IsClifford U := by
  apply isClifford_of_generators U hUl hUr _ hZ
  intro i
  obtain ⟨n,p,j,hj,h⟩ := hpair i
  exact extract_single_X p U i j hj h

end AmplitudeNorm.ComputationalReflectionNormalizer
