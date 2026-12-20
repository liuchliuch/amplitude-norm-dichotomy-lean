import AmplitudeNorm.CoherentControlRecoverySimpleSpectrum

/-! The zero-axis sector vanishes by commutant rigidity. This replaces the
paper's simultaneous spectral argument with an explicit Pauli contradiction. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CoherentControl CoherentControlResumeConditional
variable {α I : Type*} [Fintype α] [DecidableEq α]

def outputX : Matrix Bool Bool ℂ := fun a b => if a=b then 0 else 1

theorem outputX_not_commute_Z : outputX*outputZ ≠ outputZ*outputX := by
  intro he
  have h := congrArg (fun M : Matrix Bool Bool ℂ => M false true) he
  norm_num [outputX,outputZ,Matrix.mul_diagonal,Matrix.diagonal_mul] at h

/-- An arbitrary unary action on a zero-axis sector commutes with all
conditional actions. All vanishings and commutations are matrix identities. -/
theorem zero_sector_local_commute (M X : Matrix Bool Bool ℂ) (C P S : Matrix α α ℂ)
    (hsc : S*C=C*S) (hsp : S*P=0) (hps : P*S=0) :
    Matrix.kronecker X S * conditionalOperator M C P =
      conditionalOperator M C P * Matrix.kronecker X S := by
  simp only [conditionalOperator,Matrix.mul_add,Matrix.add_mul,kronecker_product,
    Matrix.one_mul,Matrix.mul_one,hsc,hsp,hps]
  simp

/-- A projection supporting no conditional axes is zero when the original
family has a commutative full commutant. The latter is proved for transported
computational observables by computational_commutant_commutative. -/
theorem zero_axis_sector_vanishes (M : I → Matrix Bool Bool ℂ) (C P : I → Matrix α α ℂ)
    (hsimple : ∀ A B : BipartiteMatrix α,
      (∀ i, A*conditionalOperator (M i) (C i) (P i)=conditionalOperator (M i) (C i) (P i)*A) →
      (∀ i, B*conditionalOperator (M i) (C i) (P i)=conditionalOperator (M i) (C i) (P i)*B) →
      A*B=B*A)
    (S : Matrix α α ℂ) (hss : S*S=S)
    (hsc : ∀ i, S*C i=C i*S) (hsp : ∀ i, S*P i=0) (hps : ∀ i, P i*S=0) : S=0 := by
  have hx (i : I) := zero_sector_local_commute (M i) outputX (C i) (P i) S (hsc i) (hsp i) (hps i)
  have hz (i : I) := zero_sector_local_commute (M i) outputZ (C i) (P i) S (hsc i) (hsp i) (hps i)
  have he := hsimple (Matrix.kronecker outputX S) (Matrix.kronecker outputZ S) hx hz
  rw [kronecker_product,kronecker_product,hss] at he
  apply kronecker_right_zero_of_left_nonzero (outputX*outputZ-outputZ*outputX) S
    (sub_ne_zero.mpr outputX_not_commute_Z)
  have h := sub_eq_zero.mpr he
  convert h using 1
  ext ⟨a,s⟩ ⟨b,t⟩
  simp [Matrix.kronecker_apply,sub_mul]

end AmplitudeNorm.CoherentControlRecovery
