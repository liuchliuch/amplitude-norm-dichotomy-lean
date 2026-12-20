import AmplitudeNorm.CompactGHZUnitary

/-! Partial traces covary under mathematical local unitary coordinates. -/
noncomputable section
namespace AmplitudeNorm.CompactGHZ

abbrev ThreeTensor := Fin 2 → Fin 2 → Fin 2 → ℂ

def actFirst (U : QubitMatrix) (s : ThreeTensor) : ThreeTensor :=
  fun i j k => ∑ a, U i a * s a j k

def actSecond (U : QubitMatrix) (s : ThreeTensor) : ThreeTensor :=
  fun i j k => ∑ a, U j a * s i a k

def actThird (U : QubitMatrix) (s : ThreeTensor) : ThreeTensor :=
  fun i j k => ∑ a, U k a * s i j a

theorem firstMarginal_actFirst (U : QubitMatrix) (s : ThreeTensor) :
    firstMarginal (actFirst U s) = U * firstMarginal s * U.conjTranspose := by
  ext i l
  simp [firstMarginal, actFirst, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two]
  ring

theorem secondMarginal_actSecond (U : QubitMatrix) (s : ThreeTensor) :
    secondMarginal (actSecond U s) = U * secondMarginal s * U.conjTranspose := by
  ext i l
  simp [secondMarginal, actSecond, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two]
  ring

theorem thirdMarginal_actThird (U : QubitMatrix) (s : ThreeTensor) :
    thirdMarginal (actThird U s) = U * thirdMarginal s * U.conjTranspose := by
  ext i l
  simp [thirdMarginal, actThird, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two]
  ring

theorem secondMarginal_actFirst (U : QubitMatrix) (hU : IsUnitary U) (s : ThreeTensor) :
    secondMarginal (actFirst U s) = secondMarginal s := by
  ext j l
  change (∑ i, ∑ k, (∑ a, U i a * s a j k) *
    (starRingEnd ℂ) (∑ b, U i b * s b l k)) = _
  rw [Finset.sum_comm]
  simp_rw [unitary_contraction U hU]
  exact Finset.sum_comm

theorem thirdMarginal_actFirst (U : QubitMatrix) (hU : IsUnitary U) (s : ThreeTensor) :
    thirdMarginal (actFirst U s) = thirdMarginal s := by
  ext k l
  change (∑ i, ∑ j, (∑ a, U i a * s a j k) *
    (starRingEnd ℂ) (∑ b, U i b * s b j l)) = _
  rw [Finset.sum_comm]
  simp_rw [unitary_contraction U hU]
  exact Finset.sum_comm

theorem firstMarginal_actSecond (U : QubitMatrix) (hU : IsUnitary U) (s : ThreeTensor) :
    firstMarginal (actSecond U s) = firstMarginal s := by
  ext i l
  change (∑ j, ∑ k, (∑ a, U j a * s i a k) *
    (starRingEnd ℂ) (∑ b, U j b * s l b k)) = _
  rw [Finset.sum_comm]
  simp_rw [unitary_contraction U hU]
  exact Finset.sum_comm

theorem thirdMarginal_actSecond (U : QubitMatrix) (hU : IsUnitary U) (s : ThreeTensor) :
    thirdMarginal (actSecond U s) = thirdMarginal s := by
  ext k l
  change (∑ i, ∑ j, (∑ a, U j a * s i a k) *
    (starRingEnd ℂ) (∑ b, U j b * s i b l)) = _
  simp_rw [unitary_contraction U hU]
  rfl

theorem firstMarginal_actThird (U : QubitMatrix) (hU : IsUnitary U) (s : ThreeTensor) :
    firstMarginal (actThird U s) = firstMarginal s := by
  ext i l
  change (∑ j, ∑ k, (∑ a, U k a * s i j a) *
    (starRingEnd ℂ) (∑ b, U k b * s l j b)) = _
  simp_rw [unitary_contraction U hU]
  rfl

theorem secondMarginal_actThird (U : QubitMatrix) (hU : IsUnitary U) (s : ThreeTensor) :
    secondMarginal (actThird U s) = secondMarginal s := by
  ext j l
  change (∑ i, ∑ k, (∑ a, U k a * s i j a) *
    (starRingEnd ℂ) (∑ b, U k b * s i l b)) = _
  simp_rw [unitary_contraction U hU]
  rfl

/-- All three marginals are identity; this is the √2-scaled convention. -/
def Balanced (s : ThreeTensor) : Prop :=
  firstMarginal s = 1 ∧ secondMarginal s = 1 ∧ thirdMarginal s = 1

theorem Balanced.actFirst {s : ThreeTensor} (hs : Balanced s)
    (U : QubitMatrix) (hU : IsUnitary U) : Balanced (actFirst U s) := by
  rcases hs with ⟨h₁,h₂,h₃⟩
  exact ⟨by rw [firstMarginal_actFirst, h₁, Matrix.mul_one, hU.2],
    by rw [secondMarginal_actFirst U hU, h₂], by rw [thirdMarginal_actFirst U hU, h₃]⟩

theorem Balanced.actSecond {s : ThreeTensor} (hs : Balanced s)
    (U : QubitMatrix) (hU : IsUnitary U) : Balanced (actSecond U s) := by
  rcases hs with ⟨h₁,h₂,h₃⟩
  exact ⟨by rw [firstMarginal_actSecond U hU, h₁],
    by rw [secondMarginal_actSecond, h₂, Matrix.mul_one, hU.2],
    by rw [thirdMarginal_actSecond U hU, h₃]⟩

theorem Balanced.actThird {s : ThreeTensor} (hs : Balanced s)
    (U : QubitMatrix) (hU : IsUnitary U) : Balanced (actThird U s) := by
  rcases hs with ⟨h₁,h₂,h₃⟩
  exact ⟨by rw [firstMarginal_actThird U hU, h₁],
    by rw [secondMarginal_actThird U hU, h₂],
    by rw [thirdMarginal_actThird, h₃, Matrix.mul_one, hU.2]⟩

def localTransform (U V W : QubitMatrix) (s : ThreeTensor) : ThreeTensor :=
  actThird W (actSecond V (actFirst U s))

theorem localTransform_comp (U V W U' V' W' : QubitMatrix) (s : ThreeTensor) :
    localTransform U' V' W' (localTransform U V W s) =
      localTransform (U' * U) (V' * V) (W' * W) s := by
  ext i j k
  simp [localTransform, actFirst, actSecond, actThird, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem unitary_mul {U V : QubitMatrix} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (U * V) := by
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.conjTranspose,
      hU.1, Matrix.one_mul, hV.1]
  · rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U V,
      hV.2, Matrix.mul_one, hU.2]

theorem actFirst_localTransform (T U V W : QubitMatrix) (s : ThreeTensor) :
    actFirst T (localTransform U V W s) = localTransform (T * U) V W s := by
  ext i j k
  simp [localTransform, actFirst, actSecond, actThird, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem Balanced.localTransform {s : ThreeTensor} (hs : Balanced s)
    (U V W : QubitMatrix) (hU : IsUnitary U) (hV : IsUnitary V) (hW : IsUnitary W) :
    Balanced (localTransform U V W s) :=
  ((hs.actFirst U hU).actSecond V hV).actThird W hW

end AmplitudeNorm.CompactGHZ
