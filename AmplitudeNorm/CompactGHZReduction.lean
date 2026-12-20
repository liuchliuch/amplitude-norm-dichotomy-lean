import AmplitudeNorm.CompactGHZCovariance

/-! Reduction of an arbitrary balanced three-qubit tensor to GHZ. -/
noncomputable section
namespace AmplitudeNorm.CompactGHZ

/-- The product in the first Schmidt support can be placed on the coordinate axes. -/
theorem balanced_axis_slice (s : ThreeTensor) (hs : Balanced s) :
    ∃ (U V W : QubitMatrix) (d : ℂ),
      IsUnitary U ∧ IsUnitary V ∧ IsUnitary W ∧ d ≠ 0 ∧
      ∀ j k, localTransform U V W s 0 j k = if j = 0 ∧ k = 0 then d else 0 := by
  obtain ⟨a,b,u,v,hab,hu,hv,hprod⟩ := firstMarginal_contains_product s 1 one_ne_zero
    (by simpa using hs.1)
  obtain ⟨r,U,hr,hU,hU₀,hU₁⟩ := nonzero_pair_unitary_row a b hab
  obtain ⟨V,d,hV,hd,hVu⟩ := nonzero_vector_to_axis u hu
  obtain ⟨W,e,hW,he,hWv⟩ := nonzero_vector_to_axis v hv
  have hslice (j k : Fin 2) : actFirst U s 0 j k = u j * v k / r := by
    simp only [actFirst, Fin.sum_univ_two, hU₀, hU₁]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hprod]
  refine ⟨U,V,W,d*e/r,hU,hV,hW,div_ne_zero (mul_ne_zero hd he) hr,?_⟩
  intro j k
  have hsep : localTransform U V W s 0 j k =
      (V.mulVec u) j * (W.mulVec v) k / r := by
    simp [localTransform, actThird, actSecond, hslice, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    ring
  rw [hsep, hVu, hWv]
  fin_cases j <;> fin_cases k <;> simp

/-- A balanced tensor whose first slice is on the product coordinate axis
has no |100⟩ coefficient, and its |000⟩ coefficient has unit modulus. -/
theorem balanced_axis_coefficients (s : ThreeTensor) (hs : Balanced s) (d : ℂ)
    (hd : d ≠ 0) (haxis : ∀ j k, s 0 j k = if j = 0 ∧ k = 0 then d else 0) :
    d * (starRingEnd ℂ) d = 1 ∧ s 1 0 0 = 0 := by
  have h₀ := congrFun (congrFun hs.1 0) 0
  have h₁ := congrFun (congrFun hs.1 0) 1
  simp [firstMarginal, Fin.sum_univ_two, haxis] at h₀ h₁
  exact ⟨h₀, h₁.resolve_left hd⟩

/-- Unrestricted normal-form reduction from the three actual marginal identities. -/
theorem balanced_to_normalForm (s : ThreeTensor) (hs : Balanced s) :
    ∃ (U V W : QubitMatrix) (a b c : ℂ),
      IsUnitary U ∧ IsUnitary V ∧ IsUnitary W ∧
      localTransform U V W s = normalForm a b c := by
  obtain ⟨U,V,W,d,hU,hV,hW,hd,haxis⟩ := balanced_axis_slice s hs
  let t := localTransform U V W s
  have ht : Balanced t := hs.localTransform U V W hU hV hW
  obtain ⟨hnorm,hzero⟩ := balanced_axis_coefficients t ht d hd haxis
  let T := rowCompletion ((starRingEnd ℂ) d) 0
  have hT : IsUnitary T := by
    apply rowCompletion_unitary
    simpa [mul_comm] using hnorm
  have hn' : (starRingEnd ℂ) d * d = 1 := by simpa [mul_comm] using hnorm
  let q := actFirst T t
  have hshape : q = normalForm (q 1 0 1) (q 1 1 0) (q 1 1 1) := by
    ext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [q, T, actFirst, rowCompletion, Fin.sum_univ_two, haxis, hzero,
        normalForm, hn', t] at *
  refine ⟨T*U,V,W,q 1 0 1,q 1 1 0,q 1 1 1,unitary_mul hT hU,hV,hW,?_⟩
  rw [← actFirst_localTransform]
  exact hshape

/-- Complete GHZ classification in the √2-scaled convention. No normal-form
or basis-existence assumption is present: the three marginals suffice. -/
theorem balanced_locally_unitary_ghz (s : ThreeTensor) (hs : Balanced s) :
    ∃ U V W : QubitMatrix, IsUnitary U ∧ IsUnitary V ∧ IsUnitary W ∧
      localTransform U V W s = normalForm 0 0 1 := by
  obtain ⟨U,V,W,a,b,c,hU,hV,hW,hshape⟩ := balanced_to_normalForm s hs
  have hn : Balanced (normalForm a b c) := by
    rw [← hshape]
    exact hs.localTransform U V W hU hV hW
  obtain ⟨P,hP₁,hP₂,hcoeff⟩ := normalForm_unitary_to_ghz a b c hn.2.1 hn.2.2
  refine ⟨P*U,V,W,unitary_mul ⟨hP₁,hP₂⟩ hU,hV,hW,?_⟩
  rw [← actFirst_localTransform, hshape]
  ext i j k
  exact hcoeff i j k

end AmplitudeNorm.CompactGHZ
