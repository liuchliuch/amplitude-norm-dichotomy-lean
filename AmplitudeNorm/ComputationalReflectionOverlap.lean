import AmplitudeNorm.ComputationalReflectionRigidity
import AmplitudeNorm.CliffordPlacement

/-! Ordered placements preserve the actual reflection family and its weighted
translations. These are the physical inputs to one-site overlap arguments. -/
noncomputable section
namespace AmplitudeNorm.ComputationalReflection
open CircuitUnitarity CircuitTensor CliffordPlacement

 theorem lift_translation_coefficients {m n : ℕ} (p : Fin m ↪ Fin n)
    (R : QMatrix m) (v : Bits m) (f : Bits m → ℂ)
    (he : ∀ y x, R y x=if y=translate v x then f x else 0) (y x : Bits n) :
    liftMatrix p R y x =
      if y=translate (extendBits p v) x then f (x ∘ p) else 0 := by
  have hi : y=translate (extendBits p v) x ↔
      SameOutside p y x ∧ y ∘ p=translate v (x ∘ p) := by
    exact eq_xor_extend_iff p v y x
  simp only [liftMatrix,he,hi]
  split_ifs <;> simp_all

 theorem lift_weighted_translation {m n : ℕ} (p : Fin m ↪ Fin n)
    (R : QMatrix m) (v : Bits m) (hw : WeightedTranslation R v) :
    WeightedTranslation (liftMatrix p R) (extendBits p v) := by
  obtain ⟨f,hf,he⟩ := hw
  exact ⟨fun x => f (x ∘ p),fun x => hf _,lift_translation_coefficients p R v f he⟩

 theorem lift_basisZ {m n : ℕ} (p : Fin m ↪ Fin n) (i : Fin m) :
    liftMatrix p (basisZ i)=basisZ (p i) := by
  ext y x
  by_cases hyx : y=x
  · subst y
    simp [liftMatrix,basisZ,SameOutside]
  · have hn : ¬(SameOutside p y x ∧ y ∘ p=x ∘ p) := by
      rintro ⟨ho,hi⟩
      apply hyx
      ext j
      by_cases hj : j ∈ Set.range p
      · obtain ⟨k,rfl⟩ := hj
        exact congrFun hi k
      · exact ho j hj
    simp only [liftMatrix,basisZ,Matrix.diagonal_apply]
    split_ifs <;> simp_all

 theorem embed_reflection {G : Library} {m n : ℕ} (p : Fin m ↪ Fin n)
    (U : Circuit G m) (i : Fin m) :
    (embed p U).eval*basisZ (p i)*(embed p U).eval.conjTranspose =
      liftMatrix p (U.eval*basisZ i*U.eval.conjTranspose) := by
  rw [embed_eval,← lift_basisZ p i,← lift_star,← lift_mul,← lift_mul]

/-- The exact already-realized circuit reflection is preserved by arbitrary
ordered placement, with no primitive SWAP or inverse gate introduced. -/
theorem placed_reflection_translation {G : Library} {m n : ℕ} (p : Fin m ↪ Fin n)
    (U : Circuit G m) (i : Fin m) {v : Bits m}
    (hw : WeightedTranslation (U.eval*basisZ i*U.eval.conjTranspose) v) :
    WeightedTranslation ((embed p U).eval*basisZ (p i)*(embed p U).eval.conjTranspose)
      (extendBits p v) := by
  rw [embed_reflection]
  exact lift_weighted_translation p _ v hw

end AmplitudeNorm.ComputationalReflection
