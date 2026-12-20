import AmplitudeNorm.ThreeWireControlRecoveryGeneration

/-! Local commutators change nonidentity tensor factors without changing support.
All replacement operations preserve the original real Lie algebra. -/
noncomputable section
namespace AmplitudeNorm.ThreeWireControlRecovery
open ConditionalHopping ThreeWireControlExtensionMasks
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}

def localJ : Matrix Bool Bool ℂ := lower - raise

def atSite (i : Fin n) (B : Matrix Bool Bool ℂ) : QMatrix n :=
  productMatrix (Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) i B)

theorem atSite_bracket (i : Fin n) (B : Matrix Bool Bool ℂ)
    (A : Fin n → Matrix Bool Bool ℂ) :
    ⁅atSite i B, productMatrix A⁆ = productMatrix (Function.update A i ⁅B, A i⁆) := by
  classical
  have hl : (fun j => Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) i B j * A j) =
      Function.update A i (B * A i) := by
    funext j
    by_cases h : j = i <;> simp [h, Function.update_of_ne]
  have hr : (fun j => A j * Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) i B j) =
      Function.update A i (A i * B) := by
    funext j
    by_cases h : j = i <;> simp [h, Function.update_of_ne]
  change productMatrix _ * productMatrix _ - productMatrix _ * productMatrix _ = _
  rw [productMatrix_mul, productMatrix_mul, hl, hr, ← productMatrix_sub_at]
  rfl

theorem product_update_smul (A : Fin n → Matrix Bool Bool ℂ) (i : Fin n)
    (B : Matrix Bool Bool ℂ) (r : ℝ) :
    productMatrix (Function.update A i (r • B)) = r • productMatrix (Function.update A i B) := by
  have h := productMatrix_linear_at A i B 0 r 0
  simpa only [smul_zero, add_zero, zero_smul] using h

theorem factor_bracket_mem (H : LieSubalgebra ℝ (QMatrix n))
    (A : Fin n → Matrix Bool Bool ℂ) (i : Fin n) (B C : Matrix Bool Bool ℂ)
    (hB : atSite i B ∈ H) (hC : productMatrix (Function.update A i C) ∈ H) :
    productMatrix (Function.update A i ⁅B,C⁆) ∈ H := by
  have h := H.lie_mem hB hC
  rw [atSite_bracket] at h
  simpa only [Function.update_self, Function.update_idem] using h

theorem zx_bracket : ⁅z, localX⁆ = (2 : ℝ) • localJ := by
  change z * localX - localX * z = _
  ext y x
  cases y <;> cases x <;>
    norm_num [LieRing.ofAssociativeRing, localX, localJ, z, lower, raise,
      Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply, Complex.real_smul]

theorem zj_bracket : ⁅z, localJ⁆ = (2 : ℝ) • localX := by
  change z * localJ - localJ * z = _
  ext y x
  cases y <;> cases x <;>
    norm_num [LieRing.ofAssociativeRing, localX, localJ, z, lower, raise,
      Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply, Complex.real_smul]

theorem jx_bracket : ⁅localJ, localX⁆ = (2 : ℝ) • z := by
  change localJ * localX - localX * localJ = _
  ext y x
  cases y <;> cases x <;>
    norm_num [LieRing.ofAssociativeRing, localX, localJ, z, lower, raise,
      Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply, Complex.real_smul]

theorem xz_bracket : ⁅localX, z⁆ = (-2 : ℝ) • localJ := by
  have h := congrArg Neg.neg zx_bracket
  change -(z * localX - localX * z) = _ at h
  change localX * z - z * localX = _
  simpa only [neg_sub, neg_smul] using h

/-- A nonzero real bracket coefficient is removed inside the real Lie algebra. -/
theorem factor_of_scaled_mem (H : LieSubalgebra ℝ (QMatrix n))
    (A : Fin n → Matrix Bool Bool ℂ) (i : Fin n) (B : Matrix Bool Bool ℂ)
    (r : ℝ) (hr : r ≠ 0) (h : productMatrix (Function.update A i (r • B)) ∈ H) :
    productMatrix (Function.update A i B) ∈ H := by
  rw [product_update_smul] at h
  exact remove_real_coefficient H r hr _ h

/-- Starting from an X factor, all three nonidentity factors are available. -/
theorem factors_of_X (H : LieSubalgebra ℝ (QMatrix n))
    (A : Fin n → Matrix Bool Bool ℂ) (i : Fin n)
    (hZ : atSite i z ∈ H) (hJ : atSite i localJ ∈ H)
    (hX : productMatrix (Function.update A i localX) ∈ H) :
    productMatrix (Function.update A i z) ∈ H ∧
    productMatrix (Function.update A i localJ) ∈ H := by
  constructor
  · have h := factor_bracket_mem H A i localJ localX hJ hX
    rw [jx_bracket] at h
    exact factor_of_scaled_mem H A i z 2 (by norm_num) h
  · have h := factor_bracket_mem H A i z localX hZ hX
    rw [zx_bracket] at h
    exact factor_of_scaled_mem H A i localJ 2 (by norm_num) h

/-- From Z or J one obtains X, using only available local X/Z directions. -/
theorem factor_X_of_Z_or_J (H : LieSubalgebra ℝ (QMatrix n))
    (A : Fin n → Matrix Bool Bool ℂ) (i : Fin n)
    (hZ : atSite i z ∈ H) (hlocalX : atSite i localX ∈ H)
    (h : productMatrix (Function.update A i z) ∈ H ∨
      productMatrix (Function.update A i localJ) ∈ H) :
    productMatrix (Function.update A i localX) ∈ H := by
  have hJ : productMatrix (Function.update A i localJ) ∈ H := by
    rcases h with h | h
    · have hh := factor_bracket_mem H A i localX z hlocalX h
      rw [xz_bracket] at hh
      exact factor_of_scaled_mem H A i localJ (-2) (by norm_num) hh
    · exact h
  have h := factor_bracket_mem H A i z localJ hZ hJ
  rw [zj_bracket] at h
  exact factor_of_scaled_mem H A i localX 2 (by norm_num) h

def IsAxisFactor (B : Matrix Bool Bool ℂ) : Prop := B = localX ∨ B = z ∨ B = localJ

theorem localJ_mem (H : LieSubalgebra ℝ (QMatrix n)) (i : Fin n)
    (hZ : atSite i z ∈ H) (hX : atSite i localX ∈ H) : atSite i localJ ∈ H := by
  have h := factor_bracket_mem H (fun _ => 1) i z localX hZ hX
  rw [zx_bracket] at h
  exact factor_of_scaled_mem H (fun _ => 1) i localJ 2 (by norm_num) h

/-- Any nonidentity real tensor basis factor can be changed to any other one. -/
theorem replace_axis_factor (H : LieSubalgebra ℝ (QMatrix n))
    (A : Fin n → Matrix Bool Bool ℂ) (i : Fin n)
    (hZ : atSite i z ∈ H) (hX : atSite i localX ∈ H)
    (hA : productMatrix A ∈ H) (hAi : IsAxisFactor (A i))
    (B : Matrix Bool Bool ℂ) (hB : IsAxisFactor B) :
    productMatrix (Function.update A i B) ∈ H := by
  have hsource : productMatrix (Function.update A i (A i)) ∈ H := by simpa using hA
  have hx : productMatrix (Function.update A i localX) ∈ H := by
    rcases hAi with he | he | he
    · simpa only [he] using hsource
    · exact factor_X_of_Z_or_J H A i hZ hX (Or.inl (he ▸ hsource))
    · exact factor_X_of_Z_or_J H A i hZ hX (Or.inr (he ▸ hsource))
  obtain ⟨hz,hj⟩ := factors_of_X H A i hZ (localJ_mem H i hZ hX) hx
  rcases hB with rfl | rfl | rfl
  · exact hx
  · exact hz
  · exact hj

/-- Simultaneous finite support-preserving replacement, with actual Lie
membership at every intermediate stage. -/
theorem replace_axis_factors (H : LieSubalgebra ℝ (QMatrix n))
    (hZ : ∀ i, atSite i z ∈ H) (hX : ∀ i, atSite i localX ∈ H)
    (A B : Fin n → Matrix Bool Bool ℂ) (S : Finset (Fin n))
    (hA : productMatrix A ∈ H)
    (haxes : ∀ i ∈ S, IsAxisFactor (A i) ∧ IsAxisFactor (B i)) :
    productMatrix (fun i => if i ∈ S then B i else A i) ∈ H := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hA
  | @insert i S hi ih =>
    have hrest := ih (fun j hj => haxes j (Finset.mem_insert_of_mem hj))
    have ha := haxes i (Finset.mem_insert_self i S)
    have hh := replace_axis_factor H (fun j => if j ∈ S then B j else A j) i
      (hZ i) (hX i) hrest (by simpa only [if_neg hi] using ha.1) (B i) ha.2
    have he : Function.update (fun j => if j ∈ S then B j else A j) i (B i) =
        (fun j => if j ∈ insert i S then B j else A j) := by
      funext j
      by_cases hji : j = i
      · subst j; simp
      · simp [Function.update_of_ne hji, hji]
    rwa [he] at hh

theorem lower_eq_XJ : lower = (1/2 : ℝ) • localX + (1/2 : ℝ) • localJ := by
  ext y x
  simp only [localX, localJ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Complex.real_smul]
  norm_num
  ring

/-- Signed local weight selection changes X to a nilpotent transition. -/
theorem lower_factor_mem (H : LieSubalgebra ℝ (QMatrix n))
    (A : Fin n → Matrix Bool Bool ℂ) (i : Fin n)
    (hZ : atSite i z ∈ H) (hA : productMatrix A ∈ H) (hi : A i = localX) :
    productMatrix (Function.update A i lower) ∈ H := by
  have hx : productMatrix (Function.update A i localX) ∈ H := by
    simpa only [← hi, Function.update_eq_self] using hA
  have h := factor_bracket_mem H A i z localX hZ hx
  rw [zx_bracket] at h
  have hj := factor_of_scaled_mem H A i localJ 2 (by norm_num) h
  rw [lower_eq_XJ, productMatrix_linear_at]
  exact H.add_mem (H.smul_mem _ hx) (H.smul_mem _ hj)

/-- A nonlocal real tensor-axis product yields a genuine two-wire XX flow.
All spectator normalization, nilpotence, and physical pinning are proved here;
only availability of the starting product and local controls is required. -/
theorem pairXX_of_axis_product {G : Library}
    (A : Fin n → Matrix Bool Bool ℂ) (hA : productMatrix A ∈ PhysicalFlowClosure.physicalLie G n)
    (hZ : ∀ i, atSite i z ∈ PhysicalFlowClosure.physicalLie G n)
    (hX : ∀ i, atSite i localX ∈ PhysicalFlowClosure.physicalLie G n)
    (haxes : ∀ i, A i = 1 ∨ IsAxisFactor (A i))
    (p : Fin 2 ↪ Fin n) (h0 : A (p 0) ≠ 1) (h1 : A (p 1) ≠ 1) :
    pairXX ∈ PhysicalFlowClosure.physicalLie G 2 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i => A i ≠ 1)
  let B : Fin n → Matrix Bool Bool ℂ := fun i => if i = p 0 ∨ i = p 1 then localX else z
  let C : Fin n → Matrix Bool Bool ℂ := fun i => if i ∈ S then B i else A i
  have hC : productMatrix C ∈ PhysicalFlowClosure.physicalLie G n := by
    apply replace_axis_factors _ hZ hX A B S hA
    intro i hi
    have hn : A i ≠ 1 := (Finset.mem_filter.mp hi).2
    refine ⟨(haxes i).resolve_left hn, ?_⟩
    dsimp [B]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hc0 : C (p 0) = localX := by simp [C, S, B, h0]
  have hc1 : C (p 1) = localX := by simp [C, S, B, h1]
  have hp : p 1 ≠ p 0 := fun he => (by decide : (1 : Fin 2) ≠ 0) (p.injective he)
  have hlower := lower_factor_mem _ C (p 0) (hZ (p 0)) hC hc0
  apply pairXX_of_pinned_product p (Function.update C (p 0) lower) hlower
  · simp
  · simpa [Function.update_of_ne hp] using hc1
  · intro i hi
    have hi0 : i ≠ p 0 := fun he => hi ⟨0, he.symm⟩
    have hi1 : i ≠ p 1 := fun he => hi ⟨1, he.symm⟩
    rw [Function.update_of_ne hi0]
    by_cases hs : i ∈ S
    · simp [C, hs, B, hi0, hi1, z, Matrix.diagonal_apply]
    · have ha : A i = 1 := by simpa [S] using hs
      simp [C, hs, ha]

end AmplitudeNorm.ThreeWireControlRecovery
