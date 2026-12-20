import AmplitudeNorm.CliffordStabilizers

/-! Literal single-site X/Z generators suffice for Clifford normalization.
The reverse implication is derived from the finite Pauli group, not assumed. -/
noncomputable section
namespace AmplitudeNorm.PauliGeneratorClosure
open PauliCentralizer PauliAlgebra CliffordStabilizers
variable {n : ℕ}

def singleBit (i : Fin n) : Bits n := fun j => decide (j=i)
def mask (s : Finset (Fin n)) : Bits n := fun i => decide (i ∈ s)

theorem mask_insert (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    mask (insert i s)=xorBits (singleBit i) (mask s) := by
  funext j
  by_cases hj : j=i
  · subst j; simp [mask,singleBit,xorBits,hi]
  · simp [mask,singleBit,xorBits,hj]

theorem bits_induction (P : Bits n → Prop) (h0 : P (fun _=>false))
    (hs : ∀i a, P a → P (xorBits (singleBit i) a)) : ∀a, P a := by
  have hmask (s : Finset (Fin n)) : P (mask s) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : mask (∅ : Finset (Fin n))=(fun _=>false) := by funext i; simp [mask]
      rw [he]
      exact h0
    | @insert i s hi h => rw [mask_insert s i hi]; exact hs i (mask s) h
  intro a
  convert hmask (Finset.univ.filter fun i => a i=true) using 1
  funext i
  cases ha : a i <;> simp [mask,ha]

theorem one_isPauli : IsPauli (1 : QMatrix n) := by
  simpa only [X_zero] using X_isPauli (fun _ : Fin n => false)

theorem conjugate_mul (U A B : QMatrix n) (hU : U.conjTranspose*U=1) :
    U*(A*B)*U.conjTranspose=(U*A*U.conjTranspose)*(U*B*U.conjTranspose) := by
  calc
    _ = U*(A*(U.conjTranspose*U)*B)*U.conjTranspose := by rw [hU,Matrix.mul_one]
    _ = _ := by noncomm_ring

theorem conjugate_cancel (U A : QMatrix n) (hU : U.conjTranspose*U=1) :
    U.conjTranspose*(U*A*U.conjTranspose)*U=A := by
  calc
    _ = (U.conjTranspose*U)*A*(U.conjTranspose*U) := by noncomm_ring
    _ = A := by rw [hU,Matrix.one_mul,Matrix.mul_one]

theorem conjugate_family_of_single (U : QMatrix n)
    (hUl : U.conjTranspose*U=1) (hUr : U*U.conjTranspose=1)
    (F : Bits n → QMatrix n) (h0 : F (fun _=>false)=1)
    (hm : ∀a b, F (xorBits a b)=F a*F b)
    (hF : ∀i, IsPauli (U*F (singleBit i)*U.conjTranspose)) :
    ∀a, IsPauli (U*F a*U.conjTranspose) := by
  apply bits_induction
  · rw [h0,Matrix.mul_one,hUr]; exact one_isPauli
  · intro i a ha
    rw [hm,conjugate_mul U _ _ hUl]
    exact mul_isPauli (hF i) ha

theorem forward_of_generators (U : QMatrix n)
    (hUl : U.conjTranspose*U=1) (hUr : U*U.conjTranspose=1)
    (hX : ∀i, IsPauli (U*X (singleBit i)*U.conjTranspose))
    (hZ : ∀i, IsPauli (U*Z (singleBit i)*U.conjTranspose)) :
    ∀P, IsPauli P → IsPauli (U*P*U.conjTranspose) := by
  have hx := conjugate_family_of_single U hUl hUr X X_zero (fun a b => (X_xor a b).symm) hX
  have hz := conjugate_family_of_single U hUl hUr Z Z_zero (fun a b => (Z_xor a b).symm) hZ
  rintro P ⟨a,b,k,rfl⟩
  rw [pauli_eq_XZ,Matrix.mul_smul,Matrix.smul_mul]
  apply phase_isPauli
  rw [conjugate_mul U _ _ hUl]
  exact mul_isPauli (hx a) (hz b)

/-- Invertibility and finiteness make forward normalization onto; the opposite
Pauli conjugation direction is therefore a theorem. -/
theorem reverse_of_forward (U : QMatrix n)
    (hUl : U.conjTranspose*U=1)
    (hforward : ∀P, IsPauli P → IsPauli (U*P*U.conjTranspose)) :
    ∀P, IsPauli P → IsPauli (U.conjTranspose*P*U) := by
  let S := {P : QMatrix n // IsPauli P}
  letI : Finite S := (finite_pauli n).to_subtype
  let f : S → S := fun P => ⟨U*P.val*U.conjTranspose,hforward P P.property⟩
  have hi : Function.Injective f := by
    intro P Q h
    have hh := congrArg (fun M : S => U.conjTranspose*M.val*U) h
    change U.conjTranspose*(U*P.val*U.conjTranspose)*U=
      U.conjTranspose*(U*Q.val*U.conjTranspose)*U at hh
    rw [conjugate_cancel U _ hUl,conjugate_cancel U _ hUl] at hh
    exact Subtype.ext hh
  intro P hP
  obtain ⟨Q,hQ⟩ := Finite.surjective_of_injective hi (⟨P,hP⟩ : S)
  have he := congrArg (fun M : S => U.conjTranspose*M.val*U) hQ
  change U.conjTranspose*(U*Q.val*U.conjTranspose)*U=U.conjTranspose*P*U at he
  rw [conjugate_cancel U _ hUl] at he
  exact he ▸ Q.property

theorem isClifford_of_generators (U : QMatrix n)
    (hUl : U.conjTranspose*U=1) (hUr : U*U.conjTranspose=1)
    (hX : ∀i, IsPauli (U*X (singleBit i)*U.conjTranspose))
    (hZ : ∀i, IsPauli (U*Z (singleBit i)*U.conjTranspose)) : IsClifford U := by
  have h := forward_of_generators U hUl hUr hX hZ
  exact ⟨h,reverse_of_forward U hUl h⟩

end AmplitudeNorm.PauliGeneratorClosure
