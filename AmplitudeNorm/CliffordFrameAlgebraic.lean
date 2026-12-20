import AmplitudeNorm.CliffordAlgebraic

/-! An algebraic common diagonal Clifford frame exists whenever the original
complex unit-modulus frame exists. The proof uses entry power ratios and the
native algebraic determinant, not real-closed-field transfer. -/
noncomputable section
namespace AmplitudeNorm.CliffordFrameAlgebraic
open CliffordAlgebraic
variable {n : ℕ}

def weight (x : Bits n) : ℕ := ∑ i, if x i then 1 else 0

def normalized (D : DiagonalUnaryFrame) : DiagonalUnaryFrame where
  entry b := D.entry b / D.entry false
  unit_modulus b := by simp [norm_div, D.unit_modulus]

def identityFrame : DiagonalUnaryFrame where
  entry _ := 1
  unit_modulus _ := norm_one

theorem entry_ne_zero (D : DiagonalUnaryFrame) (b : Bool) : D.entry b ≠ 0 := by
  intro h
  have := D.unit_modulus b
  simpa [h] using this

theorem normalized_tensorEntry (D : DiagonalUnaryFrame) (x : Bits n) :
    (normalized D).tensorEntry x = D.tensorEntry x / D.entry false ^ n := by
  simp [DiagonalUnaryFrame.tensorEntry, normalized, Finset.prod_div_distrib]

theorem conjugate_div (D : DiagonalUnaryFrame) (U : QMatrix n) (y x : Bits n) :
    D.conjugate U y x = U y x * (D.tensorEntry x / D.tensorEntry y) := by
  rw [DiagonalUnaryFrame.conjugate, Complex.star_def,
    ← Complex.inv_eq_conj (D.norm_tensorEntry y)]
  simp only [div_eq_mul_inv]
  ring

theorem normalized_conjugate (D : DiagonalUnaryFrame) (U : QMatrix n) :
    (normalized D).conjugate U = D.conjugate U := by
  ext y x
  rw [conjugate_div, conjugate_div, normalized_tensorEntry, normalized_tensorEntry]
  have h := pow_ne_zero n (entry_ne_zero D false)
  field_simp

theorem normalized_tensor_power (D : DiagonalUnaryFrame) (x : Bits n) :
    (normalized D).tensorEntry x = (D.entry true / D.entry false) ^ weight x := by
  unfold DiagonalUnaryFrame.tensorEntry weight
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i hi
  cases hx : x i <;> simp [normalized, hx, entry_ne_zero D false]

theorem conjugate_star (D : DiagonalUnaryFrame) (U : QMatrix n) :
    D.conjugate U.conjTranspose = (D.conjugate U).conjTranspose := by
  simp only [D.conjugate_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem conjugate_left_unitary (D : DiagonalUnaryFrame) (U : QMatrix n)
    (hu : U.conjTranspose * U = 1) :
    (D.conjugate U).conjTranspose * D.conjugate U = 1 := by
  rw [← conjugate_star, ← D.conjugate_mul, hu, D.conjugate_one]

theorem conjugate_det (D : DiagonalUnaryFrame) (U : QMatrix n) :
    (D.conjugate U).det = U.det := by
  have he := congrArg Matrix.det (D.tensorMatrix_left_unitary n)
  rw [Matrix.det_mul, Matrix.det_one] at he
  rw [D.conjugate_eq, Matrix.det_mul, Matrix.det_mul]
  calc
    _ = U.det * ((D.tensorMatrix n).conjTranspose.det * (D.tensorMatrix n).det) := by ring
    _ = U.det := by rw [he, mul_one]

/-- Every framed native gate is algebraic despite the initially arbitrary frame. -/
theorem framed_gate_algebraic (G : Library) (D : DiagonalUnaryFrame)
    (hD : ∀ g, IsClifford (D.conjugate (G.matrix g))) (g : Fin G.gateCount) :
    ∀ y x, IsAlgebraic ℚ (D.conjugate (G.matrix g) y x) := by
  apply entries_algebraic_of_det _ (conjugate_left_unitary D _ (G.left_unitary g)) (hD g)
  rw [conjugate_det]
  exact determinant_algebraic _ (G.algebraic g)

/-- A nonzero entry exposes an algebraic quotient of powers of the frame ratio. -/
theorem frame_power_quotient_algebraic (G : Library) (D : DiagonalUnaryFrame)
    (hD : ∀ g, IsClifford (D.conjugate (G.matrix g))) (g : Fin G.gateCount)
    (y x : Bits (G.arity g)) (hU : G.matrix g y x ≠ 0) :
    IsAlgebraic ℚ ((D.entry true / D.entry false)^weight x /
      (D.entry true / D.entry false)^weight y) := by
  have ha := algebraic_div (framed_gate_algebraic G D hD g y x) (G.algebraic g y x)
  rw [← normalized_conjugate D (G.matrix g), conjugate_div,
    normalized_tensor_power, normalized_tensor_power] at ha
  convert ha using 1 <;> field_simp

/-- A nontrivial Hamming-weight transition forces the frame ratio to be algebraic. -/
theorem frame_ratio_algebraic (G : Library) (D : DiagonalUnaryFrame)
    (hD : ∀ g, IsClifford (D.conjugate (G.matrix g))) (g : Fin G.gateCount)
    (y x : Bits (G.arity g)) (hU : G.matrix g y x ≠ 0) (hw : weight x ≠ weight y) :
    IsAlgebraic ℚ (D.entry true / D.entry false) := by
  have ha := frame_power_quotient_algebraic G D hD g y x hU
  have ht : D.entry true / D.entry false ≠ 0 := div_ne_zero (entry_ne_zero D true) (entry_ne_zero D false)
  rcases lt_or_gt_of_ne hw with h | h
  · have hb := IsAlgebraic.inv_iff.mpr ha
    rw [inv_div] at hb
    rw [div_eq_mul_inv, ← pow_sub₀ _ ht (Nat.le_of_lt h)] at hb
    exact IsAlgebraic.of_pow (Nat.sub_pos_of_lt h) hb
  · rw [div_eq_mul_inv, ← pow_sub₀ _ ht (Nat.le_of_lt h)] at ha
    exact IsAlgebraic.of_pow (Nat.sub_pos_of_lt h) ha

theorem weight_preserving_conjugate (D : DiagonalUnaryFrame) (U : QMatrix n)
    (hw : ∀ y x, U y x ≠ 0 → weight x = weight y) : D.conjugate U = U := by
  rw [← normalized_conjugate D U]
  ext y x
  rw [conjugate_div, normalized_tensor_power, normalized_tensor_power]
  by_cases h : U y x = 0
  · simp [h]
  · rw [hw y x h, div_self (pow_ne_zero _ (div_ne_zero (entry_ne_zero D true)
      (entry_ne_zero D false))), mul_one]

/-- Original common-frame membership supplies an algebraic common frame.
At zero arity all weights are zero, so the identity-frame branch applies. -/
theorem exists_algebraic_frame (G : Library) (hG : G.HasCommonDiagonalCliffordFrame) :
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧
      ∀ g, IsClifford (D.conjugate (G.matrix g)) := by
  classical
  obtain ⟨D,hD⟩ := hG
  by_cases hw : ∃ g, ∃ y x : Bits (G.arity g),
      G.matrix g y x ≠ 0 ∧ weight x ≠ weight y
  · obtain ⟨g,y,x,hU,hw⟩ := hw
    have ht := frame_ratio_algebraic G D hD g y x hU hw
    refine ⟨normalized D, ?_, ?_⟩
    · intro b
      cases b
      · simpa [normalized, entry_ne_zero D false] using
          (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))
      · exact ht
    · intro g
      rw [normalized_conjugate]
      exact hD g
  · refine ⟨identityFrame, (fun _ => isAlgebraic_one), ?_⟩
    intro g
    have hweight : ∀ y x, G.matrix g y x ≠ 0 → weight x = weight y := by
      intro y x hU
      by_contra hn
      exact hw ⟨g,y,x,hU,hn⟩
    have hg := hD g
    rw [weight_preserving_conjugate D _ hweight] at hg
    have hid : identityFrame.conjugate (G.matrix g) = G.matrix g := by
      ext y x
      simp [DiagonalUnaryFrame.conjugate, DiagonalUnaryFrame.tensorEntry, identityFrame]
    rw [hid]
    exact hg

end AmplitudeNorm.CliffordFrameAlgebraic
