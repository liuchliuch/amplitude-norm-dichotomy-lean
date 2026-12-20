import AmplitudeNorm.CoherentRealFrameRecoveryClosed
import AmplitudeNorm.CoherentRealFrameRecoveryAlgebraic

/-! Three-point identification of a semantic real circle. No coordinate change
in this file is asserted available as a physical gate. -/
noncomputable section
namespace AmplitudeNorm.CoherentRealFrameRecovery
open Matrix
open scoped BigOperators

/-- An injective complex matrix with real projective columns and real
projective column sum has one common real phase. -/
theorem matrix_real_of_columns_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (R V : Matrix ι ι ℂ) (hVR : V * R = 1)
    (hc : ∀ j, ProjectivelyRealVector (fun i => R i j))
    (hs : ProjectivelyRealVector (R.mulVec (fun _ => 1))) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, (c * R i j).im = 0 := by
  choose d hd using fun j => conjugate_eq_smul_of_projectively_real _ (hc j)
  obtain ⟨e,he⟩ := conjugate_eq_smul_of_projectively_real _ hs
  have heq : R.mulVec d = R.mulVec (fun _ => e) := by
    ext i
    have hh := congrFun he i
    simp only [Matrix.mulVec, dotProduct, mul_one, star_sum, Pi.smul_apply,
      smul_eq_mul] at hh
    calc
      ∑ j, R i j * d j = ∑ j, star (R i j) := by
        apply Finset.sum_congr rfl
        intro j _
        have hj := congrFun (hd j) i
        simpa [mul_comm] using hj.symm
      _ = e * ∑ j, R i j := hh
      _ = ∑ j, R i j * e := by rw [Finset.mul_sum]; congr 1; funext j; ring
  have hd' : d = fun _ => e := by
    have hh := congrArg (fun v => V.mulVec v) heq
    simpa [Matrix.mulVec_mulVec, hVR] using hh
  have hentry (i j) : star (R i j) = e * R i j := by
    simpa [hd'] using congrFun (hd j) i
  have hn : R ≠ 0 := by intro hz; simp [hz] at hVR
  obtain ⟨i,j,hij⟩ : ∃ i j, R i j ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hn (by ext i j; exact hh i j)
  have he0 : e ≠ 0 := by
    intro hz
    have hh := hentry i j
    simp only [hz,zero_mul] at hh
    exact hij (star_eq_zero.mp hh)
  refine ⟨(R i j)⁻¹, inv_ne_zero hij, ?_⟩
  intro a b
  have he : star ((R i j)⁻¹ * R a b) = (R i j)⁻¹ * R a b := by
    simp only [star_mul,star_inv₀]
    rw [hentry,hentry]
    field_simp
  have hh := congrArg Complex.im he
  simp only [Complex.star_def,Complex.conj_im] at hh
  linarith

/-- Projective reality is unchanged by multiplying a vector by a nonzero scalar. -/
theorem projectivelyRealVector_smul_iff {ι : Type*} (v : ι → ℂ)
    {a : ℂ} (ha : a ≠ 0) : ProjectivelyRealVector (a • v) ↔ ProjectivelyRealVector v := by
  constructor
  · rintro ⟨c,hc,hr⟩
    exact ⟨c*a,mul_ne_zero hc ha,by simpa [mul_assoc] using hr⟩
  · rintro ⟨c,hc,hr⟩
    refine ⟨c/a,div_ne_zero hc ha,?_⟩
    intro i
    convert hr i using 1
    simp only [Pi.smul_apply,smul_eq_mul]
    congr 1
    field_simp

/-- An injective projectively real matrix preserves and reflects the real cone. -/
theorem projectivelyRealVector_mulVec_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R V : Matrix ι ι ℂ) (hVR : V*R=1)
    (hR : ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, (c*R i j).im=0) (v : ι → ℂ) :
    ProjectivelyRealVector (R.mulVec v) ↔ ProjectivelyRealVector v := by
  obtain ⟨c,hc,hr⟩ := hR
  have hs (i j) : star (c*R i j)=c*R i j := by
    apply Complex.ext
    · rfl
    · change -(c*R i j).im=(c*R i j).im
      rw [hr]; simp
  constructor
  · intro hv
    have hw := (projectivelyRealVector_smul_iff (R.mulVec v) hc).mpr hv
    obtain ⟨d,hd⟩ := conjugate_eq_smul_of_projectively_real _ hw
    have he : (c • R).mulVec (fun i => star (v i)) = (c • R).mulVec (d • v) := by
      ext i
      have hh := congrFun hd i
      change star (c * R.mulVec v i) = d * (c * R.mulVec v i) at hh
      calc
        _ = star (c * R.mulVec v i) := by
          simp only [Matrix.mulVec,dotProduct,Matrix.smul_apply,smul_eq_mul,
            Finset.mul_sum,star_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [show c*(R i j*v j)=(c*R i j)*v j by ring,star_mul,hs]
          ring
        _ = d * (c * R.mulVec v i) := hh
        _ = _ := by simp [Matrix.mulVec_smul,Matrix.smul_mulVec,mul_comm]
    have he' : (fun i => star (v i))=d • v := by
      have hh := congrArg (fun w => V.mulVec w) he
      have hh' : c • (fun i => star (v i))=c • (d • v) := by
        simpa only [Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
          hVR,Matrix.one_mulVec,smul_smul,mul_comm c d] using hh
      simpa only [smul_smul,← mul_assoc,inv_mul_cancel₀ hc,one_smul,one_mul] using
        congrArg (fun w => c⁻¹ • w) hh'
    rw [projectivelyRealVector_iff_wedges]
    intro i j
    have hi := congrFun he' i
    have hj := congrFun he' j
    change star (v i)=d*v i at hi
    change star (v j)=d*v j at hj
    rw [hi,hj]
    ring
  · rintro ⟨a,ha,har⟩
    refine ⟨c*a,mul_ne_zero hc ha,?_⟩
    intro i
    have he : c*a*R.mulVec v i=∑ j,(c*R i j)*(a*v j) := by
      simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [he,Complex.im_sum]
    apply Finset.sum_eq_zero
    intro j _
    simp [Complex.mul_im,hr,har]

/-- Three real-circle points determine the whole circle. The computational
pair and a full-support seed suffice; this works even for a general invertible
semantic coordinate transformation. -/
theorem circle_identification_by_seed {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (U V : Matrix ι ι ℂ) (hVU : V*U=1)
    (a : ι → ℂ) (ha : ∀ i, a i ≠ 0)
    (hcomp : ∀ j, ProjectivelyRealVector (fun i => U i j))
    (hseed : ProjectivelyRealVector (U.mulVec a)) (w : ι → ℂ) :
    ProjectivelyRealVector (U.mulVec w) ↔
      ProjectivelyRealVector (fun i => w i / a i) := by
  let R := U * Matrix.diagonal a
  let S := Matrix.diagonal (fun i => (a i)⁻¹) * V
  have hSR : S*R=1 := by
    dsimp [S,R]
    rw [mul_assoc,← mul_assoc V U,hVU,one_mul,Matrix.diagonal_mul_diagonal]
    simp [ha]
  have hcol : ∀ j, ProjectivelyRealVector (fun i => R i j) := by
    intro j
    have hh := (projectivelyRealVector_smul_iff (fun i => U i j) (ha j)).mpr (hcomp j)
    change ProjectivelyRealVector (fun i => a j * U i j) at hh
    convert hh using 1
    funext i
    simp only [R,Matrix.mul_diagonal]
    ring
  have hsum : ProjectivelyRealVector (R.mulVec (fun _ => 1)) := by
    have he : R.mulVec (fun _ => 1)=U.mulVec a := by
      dsimp [R]
      rw [← Matrix.mulVec_mulVec]
      congr 1
      ext i
      simp only [Matrix.mulVec_diagonal,mul_one]
    rw [he]
    exact hseed
  have hR := matrix_real_of_columns_sum R S hSR hcol hsum
  have he : R.mulVec (fun i => w i/a i)=U.mulVec w := by
    dsimp [R]
    rw [← Matrix.mulVec_mulVec]
    congr 1
    ext i
    rw [Matrix.mulVec_diagonal]
    field_simp [ha i]
  rw [← he]
  exact projectivelyRealVector_mulVec_iff R S hSR hR _

/-- Independent nonzero real coordinate scalings preserve the real cone. -/
theorem projectivelyRealVector_real_scale_iff {ι : Type*} (r : ι → ℝ)
    (hr : ∀ i, r i ≠ 0) (w : ι → ℂ) :
    ProjectivelyRealVector (fun i => (r i : ℂ)*w i) ↔ ProjectivelyRealVector w := by
  constructor
  · rintro ⟨c,hc,hw⟩
    refine ⟨c,hc,?_⟩
    intro i
    have he : c*((r i : ℂ)*w i)=(r i : ℂ)*(c*w i) := by ring
    have hh := hw i
    rw [he,Complex.mul_im] at hh
    simpa [hr i] using hh
  · rintro ⟨c,hc,hw⟩
    refine ⟨c,hc,?_⟩
    intro i
    have he : c*((r i : ℂ)*w i)=(r i : ℂ)*(c*w i) := by ring
    rw [he,Complex.mul_im]
    simp [hw]

/-- The phase frame selected from an algebraic coherent seed identifies the
entire invariant circle, rather than just realifying that one seed. -/
theorem algebraic_diagonal_circle_identification
    (U : Matrix Bool Bool ℂ) (hU : U.conjTranspose*U=1)
    (a : Bool → ℂ) (ha : ∀ b, a b ≠ 0) (halg : ∀ b, IsAlgebraic ℚ (a b))
    (hcomp : ∀ j, ProjectivelyRealVector (fun i => U i j))
    (hseed : ProjectivelyRealVector (U.mulVec a)) :
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧
      ∀ w : Bool → ℂ, ProjectivelyRealVector (U.mulVec w) ↔
        ProjectivelyRealVector (fun b => star (D.entry b)*w b) := by
  obtain ⟨D,hD,hDa⟩ := algebraic_diagonal_frame a ha halg
  refine ⟨D,hD,?_⟩
  intro w
  rw [circle_identification_by_seed U U.conjTranspose hU a ha hcomp hseed]
  have hn (b) : ‖a b‖ ≠ 0 := norm_ne_zero_iff.mpr (ha b)
  have he (b) : star (D.entry b)*w b=(‖a b‖ : ℂ)*(w b/a b) := by
    have hh := hDa b
    apply (mul_right_cancel₀ (ha b))
    calc
      (star (D.entry b)*w b)*a b=(star (D.entry b)*a b)*w b := by ring
      _ = (‖a b‖ : ℂ)*w b := by rw [hh]
      _ = ((‖a b‖ : ℂ)*(w b/a b))*a b := by field_simp [ha]
  simp_rw [he]
  exact (projectivelyRealVector_real_scale_iff (fun b => ‖a b‖) hn _).symm

end AmplitudeNorm.CoherentRealFrameRecovery
