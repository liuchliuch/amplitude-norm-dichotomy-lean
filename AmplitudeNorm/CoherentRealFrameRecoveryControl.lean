import AmplitudeNorm.CoherentRealFrameRecoveryNative

/-! The same algebraic diagonal frame retains real unary control. Circle
equality alone is not used as a control premise: real-form Lie containment is
an explicit, separate upstream hypothesis. -/
noncomputable section
namespace AmplitudeNorm.CoherentRealFrameRecovery
open Matrix CoherentControl CompactUnary PhysicalFlowClosure FramedPhysicalPairing
open ThreeWireControlExtension

/-- A projectively real matrix conjugates real matrices to real matrices. -/
theorem real_conjugation_of_projectively_real {ι : Type*} [Fintype ι]
    (R X : Matrix ι ι ℂ)
    (hR : ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, (c*R i j).im=0)
    (hX : ∀ i j, (X i j).im=0) :
    ∀ i j, ((R*X*R.conjTranspose) i j).im=0 := by
  have hr : ProjectivelyRealVector (fun p : ι × ι => R p.1 p.2) := by
    obtain ⟨c,hc,hr⟩ := hR
    exact ⟨c,hc,fun p => hr p.1 p.2⟩
  have hcross (a b c d) : (R a b*star (R c d)).im=0 := by
    have hh := sub_eq_zero.mp (conjugate_wedge_zero hr (a,b) (c,d))
    have he : star (R a b*star (R c d))=R a b*star (R c d) := by
      simpa only [star_mul,star_star] using hh.symm
    have hi := congrArg Complex.im he
    simp only [Complex.star_def,Complex.conj_im] at hi
    simp only [Complex.star_def]
    linarith
  intro i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul,Complex.im_sum]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro l _
  have he : R i l*X l k*star (R j k)=(R i l*star (R j k))*X l k := by ring
  rw [he,Complex.mul_im,hcross,hX]
  simp

/-- The semantic transition U·D is projectively real, since it preserves the
entire real circle. The computational columns and the all-ones vector suffice. -/
theorem frame_transition_projectively_real {G : Library} (D : DiagonalUnaryFrame)
    (U : Matrix Bool Bool ℂ) (hU : U.conjTranspose*U=1)
    (hcircle : ∀ v : UnaryState, v∈rectangularClosure G 0 1 ↔
      ProjectivelyRealVector (U.mulVec (fun b => v (fun _ => b) Fin.elim0)))
    (hDcircle : UnaryRealCircle G D) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, (c*(U*Matrix.diagonal D.entry) i j).im=0 := by
  let R := U*Matrix.diagonal D.entry
  let V := Matrix.diagonal (fun b => star (D.entry b))*U.conjTranspose
  have hVR : V*R=1 := by
    dsimp [V,R]
    rw [mul_assoc,← mul_assoc U.conjTranspose U,hU,one_mul,Matrix.diagonal_mul_diagonal]
    congr 1
    ext b
    simp [Complex.star_def,Complex.conj_mul',D.unit_modulus]
  have hmatch (w : Bool → ℂ) : ProjectivelyRealVector (U.mulVec w) ↔
      ProjectivelyRealVector (fun b => star (D.entry b)*w b) := by
    let v : UnaryState := fun x _ => w (x 0)
    exact (hcircle v).symm.trans (hDcircle v)
  apply matrix_real_of_columns_sum R V hVR
  · intro j
    have hh := (hmatch (Pi.single j (D.entry j))).mpr ?_
    · rw [Matrix.mulVec_single] at hh
      change ProjectivelyRealVector (fun i => U i j*D.entry j) at hh
      convert hh using 1
      ext i
      simp only [R,Matrix.mul_diagonal]
    · refine ⟨1,one_ne_zero,?_⟩
      intro b
      by_cases hb : b=j
      · subst b
        simp [Complex.star_def,Complex.conj_mul',D.unit_modulus]
      · simp [Pi.single_eq_of_ne hb]
  · have hh := (hmatch D.entry).mpr ?_
    · have he : R.mulVec (fun _ => 1)=U.mulVec D.entry := by
        dsimp [R]
        rw [← Matrix.mulVec_mulVec]
        congr 1
        ext b
        simp only [Matrix.mulVec_diagonal,mul_one]
      rwa [he]
    · refine ⟨1,one_ne_zero,?_⟩
      intro b
      simp [Complex.star_def,Complex.conj_mul',D.unit_modulus]

/-- Transport of the separate real-form unary Lie containment into the same D. -/
theorem realControl_of_semantic_circle_control {G : Library} (D : DiagonalUnaryFrame)
    (U : Matrix Bool Bool ℂ) (hU : U.conjTranspose*U=1)
    (hcircle : ∀ v : UnaryState, v∈rectangularClosure G 0 1 ↔
      ProjectivelyRealVector (U.mulVec (fun b => v (fun _ => b) Fin.elim0)))
    (hDcircle : UnaryRealCircle G D)
    (hcontrol : ∀ M : QMatrix 1, M.trace=0 →
      (∀ i j, ((U*boolUnary M*U.conjTranspose) i j).im=0) → M∈physicalLie G 1) :
    RealControl (framedLie D G 1) := by
  intro X ht hr
  let B := D.tensorMatrix 1
  let Y := B*X*B.conjTranspose
  have hB : B.conjTranspose*B=1 := D.tensorMatrix_left_unitary 1
  have hB' : B*B.conjTranspose=1 := D.tensorMatrix_right_unitary 1
  have hdiag : boolUnary B=Matrix.diagonal D.entry := by
    ext a b
    have he : (fun _ : Fin 1 => a)=(fun _ : Fin 1 => b) ↔ a=b := by
      constructor
      · intro h; exact congrFun h 0
      · intro h; subst b; rfl
    simp [B,boolUnary,DiagonalUnaryFrame.tensorMatrix,DiagonalUnaryFrame.tensorEntry,
      Matrix.diagonal_apply,unaryBits,he]
  have hY : Y∈physicalLie G 1 := by
    apply hcontrol Y
    · dsimp [Y]
      rw [Matrix.trace_mul_cycle,hB,one_mul]
      exact ht
    · have he : U*boolUnary Y*U.conjTranspose=
          (U*Matrix.diagonal D.entry)*boolUnary X*(U*Matrix.diagonal D.entry).conjTranspose := by
        simp only [Y,boolUnary_mul,boolUnary_adjoint,hdiag,Matrix.conjTranspose_mul]
        simp only [mul_assoc]
      rw [he]
      apply real_conjugation_of_projectively_real _ _
        (frame_transition_projectively_real D U hU hcircle hDcircle)
      exact fun i j => hr _ _
  refine ⟨Y,hY,?_⟩
  change D.conjugate Y=X
  rw [D.conjugate_eq]
  change B.conjTranspose*(B*X*B.conjTranspose)*B=X
  simp only [← mul_assoc,hB,one_mul]
  simp only [mul_assoc,hB,mul_one]

/-- Strict coherent real-frame endpoint: one algebraic D simultaneously has
native reality and real unary control. Neither circle equality nor control is
silently inferred from the other. -/
theorem algebraic_native_control_of_semantic_circle {G : Library}
    (hcoh : G.HasForwardCoherence) (U : Matrix Bool Bool ℂ)
    (hU : U.conjTranspose*U=1)
    (hcircle : ∀ v : UnaryState, v∈rectangularClosure G 0 1 ↔
      ProjectivelyRealVector (U.mulVec (fun b => v (fun _ => b) Fin.elim0)))
    (hcontrol : ∀ M : QMatrix 1, M.trace=0 →
      (∀ i j, ((U*boolUnary M*U.conjTranspose) i j).im=0) → M∈physicalLie G 1) :
    ∃ D : DiagonalUnaryFrame, (∀ b, IsAlgebraic ℚ (D.entry b)) ∧
      RealControl (framedLie D G 1) ∧ FullSixWireControlRecovery.NativeProjectivelyReal D G := by
  obtain ⟨D,hD,hDC,hN⟩ := algebraic_native_real_frame_of_semantic_circle hcoh U hU hcircle
  exact ⟨D,hD,realControl_of_semantic_circle_control D U hU hcircle hDC hcontrol,hN⟩

end AmplitudeNorm.CoherentRealFrameRecovery
