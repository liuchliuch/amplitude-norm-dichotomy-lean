import AmplitudeNorm.CoherentRealFrameRecoveryOpenPencil
import AmplitudeNorm.CoherentReversiblePencilRecoveryWitness

/-! The original reversible pencil in an arbitrary semantic unary frame.
Both its input rays and output matrices are transported, with finite projective
exceptions retained exactly. -/
noncomputable section
namespace AmplitudeNorm.CoherentRealFrameRecovery
open Matrix CoherentUnaryLieResume CoherentUnaryLieRecovery CompactUnary
open CoherentReversiblePencilRecovery CoherentMeasurementRecovery CoherentControl

/-- Homogeneous linear extension of the original physical pencil. -/
def physicalPencilMap {G : Library} {n : ℕ} {W : QMatrix n}
    (P : ReversiblePencilWitness G W) : (Fin 2 → ℂ) →ₗ[ℂ] UnaryMatrix where
  toFun s := finUnary (s 0 • P.A₀+s 1 • P.A₁)
  map_add' s t := by ext i j; simp [finUnary,smul_eq_mul,add_mul]; ring
  map_smul' c s := by ext i j; simp [finUnary,smul_eq_mul,mul_add,mul_assoc]

theorem physicalPencilMap_injective {G : Library} {n : ℕ} {W : QMatrix n}
    (P : ReversiblePencilWitness G W) : Function.Injective (physicalPencilMap P) := by
  intro s t h
  have he : (s 0-t 0) • P.A₀+(s 1-t 1) • P.A₁=0 := by
    have hh := congrArg unaryToPhysical h
    change unaryToPhysical (finUnary _) = unaryToPhysical (finUnary _) at hh
    rw [CoherentControlRecovery.unaryToPhysical_finUnary,
      CoherentControlRecovery.unaryToPhysical_finUnary] at hh
    linear_combination (norm := module) hh
  obtain ⟨h0,h1⟩ := coefficientWedge_nonzero_independent P.A₀ P.A₁ P.row₀ P.row₁ P.independent he
  ext i
  fin_cases i
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1

/-- C maps semantic framed input vectors back to physical coordinates. -/
def framedPencilMap {G : Library} {n : ℕ} {W : QMatrix n}
    (P : ReversiblePencilWitness G W) (C : UnaryMatrixˣ) :
    (Fin 2 → ℂ) →ₗ[ℂ] UnaryMatrix where
  toFun s := (↑C⁻¹ : UnaryMatrix)*physicalPencilMap P ((C : UnaryMatrix).mulVec s)*(C : UnaryMatrix)
  map_add' s t := by simp [Matrix.mulVec_add,mul_add,add_mul]
  map_smul' c s := by simp [Matrix.mulVec_smul,Matrix.mul_smul,Matrix.smul_mul]

theorem framedPencilMap_injective {G : Library} {n : ℕ} {W : QMatrix n}
    (P : ReversiblePencilWitness G W) (C : UnaryMatrixˣ) : Function.Injective (framedPencilMap P C) := by
  intro s t h
  have hh := congrArg (fun M : UnaryMatrix => (C : UnaryMatrix)*M*(↑C⁻¹ : UnaryMatrix)) h
  have hcancel (M : UnaryMatrix) : (C : UnaryMatrix)*((↑C⁻¹ : UnaryMatrix)*M*(C : UnaryMatrix))*(↑C⁻¹ : UnaryMatrix)=M := by
    simp [← mul_assoc]
  change (C : UnaryMatrix)*((↑C⁻¹ : UnaryMatrix)*_*(C : UnaryMatrix))*(↑C⁻¹ : UnaryMatrix)=
    (C : UnaryMatrix)*((↑C⁻¹ : UnaryMatrix)*_*(C : UnaryMatrix))*(↑C⁻¹ : UnaryMatrix) at hh
  rw [hcancel,hcancel] at hh
  have hv := physicalPencilMap_injective P hh
  have hback := congrArg (fun v => (↑C⁻¹ : UnaryMatrix).mulVec v) hv
  simpa [Matrix.mulVec_mulVec] using hback

/-- An invertible input frame preserves the nonconstant affine pencil. -/
theorem framedPencil_coefficients_independent {G : Library} {n : ℕ} {W : QMatrix n}
    (P : ReversiblePencilWitness G W) (C : UnaryMatrixˣ) :
    ∀ a b : ℂ, a • framedPencilMap P C ![1,0]+b • framedPencilMap P C ![0,1]=0 → a=0 ∧ b=0 := by
  intro a b he
  have hv : a • (![1,0] : Fin 2 → ℂ)+b • ![0,1]=0 := by
    apply framedPencilMap_injective P C
    rw [map_add,map_smul,map_smul,map_zero]
    exact he
  exact ⟨by simpa using congrFun hv 0,by simpa using congrFun hv 1⟩

theorem framedPencil_affine {G : Library} {n : ℕ} {W : QMatrix n}
    (P : ReversiblePencilWitness G W) (C : UnaryMatrixˣ) (z : ℂ) :
    framedPencilMap P C ![1,z]=framedPencilMap P C ![1,0]+z • framedPencilMap P C ![0,1] := by
  have he : (![1,z] : Fin 2 → ℂ)=![1,0]+z • ![0,1] := by ext i; fin_cases i <;> simp
  rw [he,map_add,map_smul]

/-- Each nonzero excluded projective ray meets an invertibly transformed affine
chart at at most one parameter. -/
theorem transformed_affine_ray_injective (C : UnaryMatrixˣ) (s : ℂ × ℂ)
    (hs : ProjectiveGrid.NonzeroRay s) :
    Set.Subsingleton {z : ℂ | ((C : UnaryMatrix).mulVec ![1,z]) 0*s.2=
      s.1*((C : UnaryMatrix).mulVec ![1,z]) 1} := by
  intro z hz w hw
  let a : ℂ := (C : UnaryMatrix) 0 0*s.2-s.1*(C : UnaryMatrix) 1 0
  let b : ℂ := (C : UnaryMatrix) 0 1*s.2-s.1*(C : UnaryMatrix) 1 1
  have he (v : ℂ) : ((C : UnaryMatrix).mulVec ![1,v]) 0*s.2-
      s.1*((C : UnaryMatrix).mulVec ![1,v]) 1=a+v*b := by
    simp [a,b,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    ring
  have hz' : a+z*b=0 := by rw [← he]; exact sub_eq_zero.mpr hz
  have hw' : a+w*b=0 := by rw [← he]; exact sub_eq_zero.mpr hw
  have hb : b≠0 := by
    intro hb
    have ha : a=0 := by simpa [hb] using hz'
    have hdet : (C : UnaryMatrix).det≠0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp C.isUnit)
    have h0 : (C : UnaryMatrix).det*s.1=0 := by
      simp only [Matrix.det_fin_two]
      dsimp [a,b] at ha hb
      linear_combination (C : UnaryMatrix) 0 1*ha-(C : UnaryMatrix) 0 0*hb
    have h1 : (C : UnaryMatrix).det*s.2=0 := by
      simp only [Matrix.det_fin_two]
      dsimp [a,b] at ha hb
      linear_combination (C : UnaryMatrix) 1 1*ha-(C : UnaryMatrix) 1 0*hb
    rcases hs with hs | hs
    · exact hs ((mul_eq_zero.mp h0).resolve_left hdet)
    · exact hs ((mul_eq_zero.mp h1).resolve_left hdet)
  apply mul_right_cancel₀ hb
  linear_combination hz'-hw'

/-- Finite physical exceptional rays remain finite in every semantic affine chart. -/
theorem framedPencil_finite_exceptions {G : Library} {n : ℕ} {W : QMatrix n}
    (P : ReversiblePencilWitness G W) (C : UnaryMatrixˣ) :
    Set.Finite {z : ℂ | ∃ s∈P.exceptions,
      ((C : UnaryMatrix).mulVec ![1,z]) 0*s.2=s.1*((C : UnaryMatrix).mulVec ![1,z]) 1} := by
  classical
  have he : {z : ℂ | ∃ s∈P.exceptions,
      ((C : UnaryMatrix).mulVec ![1,z]) 0*s.2=s.1*((C : UnaryMatrix).mulVec ![1,z]) 1} =
      ⋃ s∈P.exceptions, {z : ℂ | ((C : UnaryMatrix).mulVec ![1,z]) 0*s.2=
        s.1*((C : UnaryMatrix).mulVec ![1,z]) 1} := by ext z; simp
  rw [he]
  apply P.exceptions_finite.biUnion
  intro s hs
  exact (transformed_affine_ray_injective C s
    (canonicalPair_nonzero (P.exceptions_preparable hs).1)).finite

/-- Every good framed parameter is still an actual reversible physical pencil
value, now conjugated into the matching semantic group. -/
theorem framedPencil_group_mem {G : Library} {n : ℕ} {W : QMatrix n}
    (P : ReversiblePencilWitness G W) (C : UnaryMatrixˣ) (z : ℂ)
    (hprep : pairState (((C : UnaryMatrix).mulVec ![1,z]) 0,
      ((C : UnaryMatrix).mulVec ![1,z]) 1) ∈ rectangularClosure G 0 1)
    (havoid : ∀ s∈P.exceptions,
      ((C : UnaryMatrix).mulVec ![1,z]) 0*s.2 ≠ s.1*((C : UnaryMatrix).mulVec ![1,z]) 1) :
    ∃ u : UnaryMatrixˣ, u∈(physicalUnaryGroup G).map (MulAut.conj C⁻¹).toMonoidHom ∧
      (u : UnaryMatrix)=framedPencilMap P C ![1,z] := by
  have hn : ProjectiveGrid.NonzeroRay (((C : UnaryMatrix).mulVec ![1,z]) 0,
      ((C : UnaryMatrix).mulVec ![1,z]) 1) := by
    by_cases h0 : ((C : UnaryMatrix).mulVec ![1,z]) 0≠0
    · exact Or.inl h0
    · right
      intro h1
      have hv : (C : UnaryMatrix).mulVec ![1,z]=0 := by
        ext i; fin_cases i
        · exact not_ne_iff.mp h0
        · exact h1
      have hh := congrArg (fun v => (↑C⁻¹ : UnaryMatrix).mulVec v) hv
      simp [Matrix.mulVec_mulVec] at hh
  obtain ⟨u,hu,hue⟩ := P.group_mem _ hn hprep havoid
  refine ⟨(MulAut.conj C⁻¹) u,⟨u,hu,rfl⟩,?_⟩
  change (↑(C⁻¹*u*(C⁻¹)⁻¹) : UnaryMatrix)=_
  simp only [inv_inv,Units.val_mul,hue]
  rfl

/-- The original witness supplies the nonconstant framed affine pencil and its
finite chart exception set, without assuming any new compiler or genericity. -/
theorem framedPencil_chart {G : Library} {n : ℕ} {W : QMatrix n}
    (P : ReversiblePencilWitness G W) (C : UnaryMatrixˣ) :
    ∃ A B : UnaryMatrix, (∀ a b : ℂ, a • A+b • B=0 → a=0 ∧ b=0) ∧
      ∃ E : Set ℂ, E.Finite ∧ ∀ z : ℂ,
        pairState (((C : UnaryMatrix).mulVec ![1,z]) 0,((C : UnaryMatrix).mulVec ![1,z]) 1) ∈
          rectangularClosure G 0 1 → z∉E →
        ∃ u : UnaryMatrixˣ, u∈(physicalUnaryGroup G).map (MulAut.conj C⁻¹).toMonoidHom ∧
          (u : UnaryMatrix)=A+z • B := by
  refine ⟨framedPencilMap P C ![1,0],framedPencilMap P C ![0,1],
    framedPencil_coefficients_independent P C,_,framedPencil_finite_exceptions P C,?_⟩
  intro z hz he
  have havoid : ∀ s∈P.exceptions,
      ((C : UnaryMatrix).mulVec ![1,z]) 0*s.2 ≠ s.1*((C : UnaryMatrix).mulVec ![1,z]) 1 := by
    intro s hs hh
    exact he ⟨s,hs,hh⟩
  obtain ⟨u,hu,hue⟩ := framedPencil_group_mem P C z hz havoid
  exact ⟨u,hu,hue.trans (framedPencil_affine P C z)⟩

end AmplitudeNorm.CoherentRealFrameRecovery
