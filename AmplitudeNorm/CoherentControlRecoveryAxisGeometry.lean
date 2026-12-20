import AmplitudeNorm.CoherentControlRecoveryCrossAxes

/-! Unoriented-axis equivalence is proved from normalized unary matrices.
No Bloch-coordinate classification or nonparallel-axis assumption is hidden. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentControlResumeConditional
open scoped ComplexOrder

def axisOfFrame (V : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ := V.conjTranspose*outputZ*V

theorem outputZ_hermitian : outputZ.IsHermitian := by
  change (Matrix.diagonal (fun b : Bool => if b then (-1 : ℂ) else 1)).IsHermitian
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro b
  cases b <;> simp [IsSelfAdjoint]

theorem outputZ_square : outputZ*outputZ=1 := by
  unfold outputZ
  rw [Matrix.diagonal_mul_diagonal]
  ext a b
  cases a <;> cases b <;> simp

theorem outputZ_trace : outputZ.trace=0 := by
  simp [outputZ,Matrix.trace,Fintype.sum_bool]

theorem axisOfFrame_hermitian (V : Matrix Bool Bool ℂ) : (axisOfFrame V).IsHermitian := by
  change (V.conjTranspose*outputZ*V).conjTranspose = V.conjTranspose*outputZ*V
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,outputZ_hermitian.eq,Matrix.mul_assoc]

theorem axisOfFrame_square (V : Matrix Bool Bool ℂ) (hV : V*V.conjTranspose=1) :
    axisOfFrame V*axisOfFrame V=1 := by
  have hV' : V.conjTranspose*V=1 := mul_eq_one_comm.mp hV
  unfold axisOfFrame
  calc
    _ = V.conjTranspose*(outputZ*(V*V.conjTranspose)*outputZ)*V := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hV,Matrix.mul_one,outputZ_square,Matrix.mul_one,hV']

theorem axisOfFrame_trace (V : Matrix Bool Bool ℂ) (hV : V*V.conjTranspose=1) :
    (axisOfFrame V).trace=0 := by
  unfold axisOfFrame
  rw [Matrix.trace_mul_cycle,hV,Matrix.one_mul,outputZ_trace]

/-- Two normalized tracefree involution axes commute only when they agree
up to sign. Hermiticity of the second matrix is not needed for this rigidity. -/
theorem commuting_axis_eq_or_neg (V N : Matrix Bool Bool ℂ) (hV : V*V.conjTranspose=1)
    (hN : N*N=1) (ht : N.trace=0)
    (hc : axisOfFrame V*N=N*axisOfFrame V) : N=axisOfFrame V ∨ N= -axisOfFrame V := by
  have hV' : V.conjTranspose*V=1 := mul_eq_one_comm.mp hV
  let D := V*N*V.conjTranspose
  have hd : D*outputZ=outputZ*D := by
    calc
      _ = V*(N*axisOfFrame V)*V.conjTranspose := by
        simp only [axisOfFrame,Matrix.mul_assoc,hV,Matrix.mul_one,D]
      _ = V*(axisOfFrame V*N)*V.conjTranspose := by rw [hc]
      _ = _ := by
        dsimp only [axisOfFrame,D]
        simp only [← Matrix.mul_assoc,hV,Matrix.one_mul]
  have h01 : D false true=0 := by
    have he := congrArg (fun A : Matrix Bool Bool ℂ => A false true) hd
    simp only [outputZ,Matrix.mul_diagonal,Matrix.diagonal_mul,Bool.false_eq_true,↓reduceIte] at he
    linear_combination -he/2
  have h10 : D true false=0 := by
    have he := congrArg (fun A : Matrix Bool Bool ℂ => A true false) hd
    simp only [outputZ,Matrix.mul_diagonal,Matrix.diagonal_mul,Bool.false_eq_true,↓reduceIte] at he
    linear_combination he/2
  have htr : D false false+D true true=0 := by
    have he : D.trace=0 := by
      dsimp only [D]
      rw [Matrix.trace_mul_cycle,hV',Matrix.one_mul,ht]
    simpa only [Matrix.trace,Matrix.diag_apply,Fintype.sum_bool,add_comm] using he
  have hsq : D*D=1 := by
    dsimp only [D]
    calc
      _ = V*(N*(V.conjTranspose*V)*N)*V.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV',Matrix.mul_one,hN,Matrix.mul_one,hV]
  have haa : D false false*D false false=1 := by
    have he := congrArg (fun A : Matrix Bool Bool ℂ => A false false) hsq
    simpa [Matrix.mul_apply,Fintype.sum_bool,h01,h10] using he
  have hprod : (D false false-1)*(D false false+1)=0 := by linear_combination haa
  have hback : V.conjTranspose*D*V=N := by
    dsimp only [D]
    simp only [← Matrix.mul_assoc,hV',Matrix.one_mul]
    rw [Matrix.mul_assoc,hV',Matrix.mul_one]
  rcases mul_eq_zero.mp hprod with hp | hp
  · have h00 : D false false=1 := sub_eq_zero.mp hp
    have h11 : D true true= -1 := by linear_combination htr-h00
    have he : D=outputZ := by
      ext a b
      cases a <;> cases b <;> simp [outputZ,Matrix.diagonal_apply,h00,h11,h01,h10]
    exact Or.inl (by rw [← hback,he]; rfl)
  · have h00 : D false false= -1 := by linear_combination hp
    have h11 : D true true=1 := by linear_combination htr-h00
    have he : D= -outputZ := by
      ext a b
      cases a <;> cases b <;> simp [outputZ,Matrix.diagonal_apply,h00,h11,h01,h10]
    exact Or.inr (by rw [← hback,he,Matrix.mul_neg,Matrix.neg_mul]; rfl)

end AmplitudeNorm.CoherentControlRecovery
