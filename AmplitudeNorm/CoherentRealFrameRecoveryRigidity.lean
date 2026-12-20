import AmplitudeNorm.FullSixWireControlRecoveryRealFrame
import AmplitudeNorm.PhysicalPairingFrame

/-! The final real-frame rigidity step. The frame remains a semantic coordinate
change; no preparation or implementation of that frame is assumed. -/
noncomputable section
namespace AmplitudeNorm.CoherentRealFrameRecovery
open Matrix
open scoped BigOperators

/-- Literal real product vectors, without a normalization requirement. -/
def RealProduct {n : ℕ} (v : Bits n → ℂ) : Prop :=
  ∃ f : Fin n → Bool → ℝ, ∀ x, v x = ∏ i, (f i (x i) : ℂ)

/-- Computational vectors are real product vectors, also at zero wires. -/
theorem realProduct_single {n : ℕ} (x : Bits n) :
    RealProduct (Pi.single x (1 : ℂ)) := by
  classical
  refine ⟨fun i b => if b = x i then 1 else 0, ?_⟩
  intro y
  by_cases h : y = x
  · subst y
    simp
  · have he : ∃ i, y i ≠ x i := Function.ne_iff.mp h
    obtain ⟨i,hi⟩ := he
    rw [Pi.single_eq_of_ne h]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

theorem realProduct_one (n : ℕ) : RealProduct (fun _ : Bits n => (1 : ℂ)) := by
  exact ⟨fun _ _ => 1, by simp⟩

/-- A map fixing all real product rays is scalar. In fact the computational
vectors and their all-ones product superposition already suffice. -/
theorem scalar_of_fixes_real_products {n : ℕ} (A : QMatrix n)
    (h : ∀ v, RealProduct v → ∃ c : ℂ, A.mulVec v = c • v) :
    ∃ c : ℂ, A = c • 1 := by
  classical
  choose d hd using fun x => h _ (realProduct_single x)
  obtain ⟨c,hc⟩ := h _ (realProduct_one n)
  have hcol (y x : Bits n) : A y x = if y = x then d x else 0 := by
    have hh := congrFun (hd x) y
    simpa [Matrix.mulVec_single_one, Pi.single_apply, eq_comm] using hh
  have hd' (x : Bits n) : d x = c := by
    have hh := congrFun hc x
    simpa [Matrix.mulVec, dotProduct, hcol] using hh
  refine ⟨c, ?_⟩
  ext y x
  simp [hcol, hd', Matrix.one_apply]

/-- Projectively real vectors are collinear with their complex conjugates. -/
theorem conjugate_eq_smul_of_projectively_real {ι : Type*} (v : ι → ℂ)
    (h : ∃ c : ℂ, c ≠ 0 ∧ ∀ i, (c * v i).im = 0) :
    ∃ d : ℂ, (fun i => star (v i)) = d • v := by
  obtain ⟨c,hc,hr⟩ := h
  refine ⟨c / star c, ?_⟩
  funext i
  have hh : star (c * v i) = c * v i := by
    apply Complex.ext
    · rfl
    · change -(c * v i).im = (c * v i).im
      rw [hr i]; simp
  rw [star_mul] at hh
  change star (v i) = c / star c * v i
  have hs : star c ≠ 0 := star_ne_zero.mpr hc
  apply (mul_left_cancel₀ hs)
  calc
    star c * star (v i) = c * v i := by simpa [mul_comm] using hh
    _ = star c * (c / star c * v i) := by field_simp

/-- A unitary sending all real product vectors to projectively real vectors
is itself projectively real. This is the paper's product-grid rigidity endpoint,
with the output-ray premise exposed rather than assumed native reality. -/
theorem projectively_real_of_real_product_images {n : ℕ} (U : QMatrix n)
    (hU : U * U.conjTranspose = 1)
    (hr : ∀ v, RealProduct v → ∃ c : ℂ, c ≠ 0 ∧
      ∀ i, (c * U.mulVec v i).im = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, (c * U i j).im = 0 := by
  classical
  let B : QMatrix n := U.map (starRingEnd ℂ)
  let A : QMatrix n := U.conjTranspose * B
  have hfix : ∀ v, RealProduct v → ∃ c : ℂ, A.mulVec v = c • v := by
    intro v hv
    obtain ⟨d,hd⟩ := conjugate_eq_smul_of_projectively_real (U.mulVec v) (hr v hv)
    have hvreal (i) : star (v i) = v i := by
      obtain ⟨f,hf⟩ := hv
      rw [hf]
      simp
    have he : B.mulVec v = fun i => star (U.mulVec v i) := by
      ext i
      simp [B, Matrix.mulVec, dotProduct, star_mul, hvreal, mul_comm]
    refine ⟨d, ?_⟩
    rw [show A = U.conjTranspose * B from rfl, ← Matrix.mulVec_mulVec, he, hd,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hU, Matrix.one_mulVec]
  obtain ⟨d,hd⟩ := scalar_of_fixes_real_products A hfix
  have hB : B = d • U := by
    have hh := congrArg (fun M : QMatrix n => U * M) hd
    simpa [A, ← mul_assoc, hU] using hh
  have hn : U ≠ 0 := by
    intro hz
    simp [hz] at hU
  obtain ⟨i,j,hij⟩ : ∃ i j, U i j ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hn (by ext i j; exact hh i j)
  have hentry (a b) : star (U a b) = d * U a b := by
    exact congrArg (fun M : QMatrix n => M a b) hB
  refine ⟨(U i j)⁻¹, inv_ne_zero hij, ?_⟩
  intro a b
  have he : star ((U i j)⁻¹ * U a b) = (U i j)⁻¹ * U a b := by
    rw [star_mul, star_inv₀]
    have hd0 : d ≠ 0 := by
      intro hz
      have hh := hentry i j
      rw [hz, zero_mul] at hh
      exact hij (star_eq_zero.mp hh)
    rw [hentry, hentry]
    field_simp
  have hh := congrArg Complex.im he
  simp only [Complex.star_def, Complex.conj_im] at hh
  linarith

/-- One common semantic diagonal frame suffices simultaneously for all native
gates once their real-product output rays have been established. -/
theorem nativeProjectivelyReal_of_real_product_images (G : Library)
    (D : DiagonalUnaryFrame)
    (hr : ∀ g v, RealProduct v → ∃ c : ℂ, c ≠ 0 ∧
      ∀ i, (c * (D.conjugate (G.matrix g)).mulVec v i).im = 0) :
    FullSixWireControlRecovery.NativeProjectivelyReal D G := by
  intro g
  apply projectively_real_of_real_product_images _ ?_ (hr g)
  rw [D.conjugate_eq]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    _ = (D.tensorMatrix (G.arity g)).conjTranspose * (G.matrix g *
      (D.tensorMatrix (G.arity g) * (D.tensorMatrix (G.arity g)).conjTranspose) *
      (G.matrix g).conjTranspose) * D.tensorMatrix (G.arity g) := by simp only [mul_assoc]
    _ = 1 := by simp [G.right_unitary]

end AmplitudeNorm.CoherentRealFrameRecovery
