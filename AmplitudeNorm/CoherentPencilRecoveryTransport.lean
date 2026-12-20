import AmplitudeNorm.CoherentPencilRecoveryWitness

/-! Exact named-port transport of the symbolic pencil certificate. All
coordinate equivalences are mathematical labels, not physical gates. -/
noncomputable section
namespace AmplitudeNorm.CoherentPencilRecovery
open MvPolynomial CompactUnary StateTensorPolynomial TensorFactorMinor CompactBoundary
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev OtherPorts (a b c : ι) := {p : ι // p ≠ a ∧ p ≠ b ∧ p ≠ c}

def triplePorts (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Bool ⊕ (Unit ⊕ OtherPorts a b c) ≃ ι where
  toFun
    | .inl false => a
    | .inl true => c
    | .inr (.inl _) => b
    | .inr (.inr p) => p.val
  invFun p := if ha : p=a then .inl false else if hc : p=c then .inl true
    else if hb : p=b then .inr (.inl ()) else .inr (.inr ⟨p,ha,hb,hc⟩)
  left_inv p := by
    rcases p with x | (u | p)
    · cases x <;> simp [hac,Ne.symm hac]
    · cases u; simp [Ne.symm hab,hbc]
    · simp [p.property.1,p.property.2.1,p.property.2.2]
  right_inv p := by
    dsimp only
    split_ifs <;> simp_all

def swapFirstTwo (τ : Type*) : Bool ⊕ (Unit ⊕ τ) ≃ Bool ⊕ (Unit ⊕ τ) where
  toFun
    | .inl false => .inr (.inl ())
    | .inl true => .inl true
    | .inr (.inl _) => .inl false
    | .inr (.inr p) => .inr (.inr p)
  invFun
    | .inl false => .inr (.inl ())
    | .inl true => .inl true
    | .inr (.inl _) => .inl false
    | .inr (.inr p) => .inr (.inr p)
  left_inv p := by rcases p with b | (u | p); cases b <;> rfl; cases u; rfl; rfl
  right_inv p := by rcases p with b | (u | p); cases b <;> rfl; cases u; rfl; rfl

def tripleTensor (v : (ι → Bool) → ℂ)
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Bool → Bool → Bool → (OtherPorts a b c → Bool) → ℂ := fun x y z s =>
  v ((Sum.elim (retainedBits x z) (Sum.elim (fun _ => y) s)) ∘
    (triplePorts a b c hab hac hbc).symm)

theorem triple_first (v : (ι → Bool) → ℂ)
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ternaryFirstThird (tripleTensor v a b c hab hac hbc)=
      fun s => v (s ∘ (triplePorts a b c hab hac hbc).symm) := by
  funext s
  apply congrArg v
  funext p
  simp only [ternaryFirstThird,tripleTensor,Function.comp_apply]
  rcases (triplePorts a b c hab hac hbc).symm p with x | (u | q)
  · cases x <;> rfl
  · cases u; rfl
  · rfl

theorem triple_second (v : (ι → Bool) → ℂ)
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ternarySecondThird (tripleTensor v a b c hab hac hbc)=
      fun s => v (s ∘ ((swapFirstTwo _).trans (triplePorts a b c hab hac hbc)).symm) := by
  funext s
  apply congrArg v
  funext p
  simp only [ternarySecondThird,tripleTensor,Function.comp_apply,
    Equiv.symm_trans_apply]
  rcases (triplePorts a b c hab hac hbc).symm p with x | (u | q)
  · cases x <;> rfl
  · cases u; rfl
  · rfl

theorem triple_symbolic_pencil (v : (ι → Bool) → ℂ)
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : symbolicMinor a c hac (tensorPolynomial v) ≠ 0)
    (hb : symbolicMinor b c hbc (tensorPolynomial v) ≠ 0) :
    ∃ z w : Bool × Bool,
      independenceMinor (tripleTensor v a b c hab hac hbc) z w ≠ 0 ∧
      (∀ e ∈ (independenceMinor (tripleTensor v a b c hab hac hbc) z w).support,
        ∀ i, e (i,false)+e (i,true)=2) ∧
      boundaryDet (tensorSlices (ternarySecondThird (tripleTensor v a b c hab hac hbc))) ≠ 0 ∧
      (∀ e ∈ (boundaryDet (tensorSlices (ternarySecondThird
          (tripleTensor v a b c hab hac hbc)))).support,
        ∀ i, e (i,false)+e (i,true)=2) := by
  apply symbolic_pencil_witness
  · rw [triple_first,tensorPolynomial_equiv]
    exact symbolicDet_rename_ne_zero (triplePorts a b c hab hac hbc) _ ha
  · rw [triple_second,tensorPolynomial_equiv]
    exact symbolicDet_rename_ne_zero ((swapFirstTwo _).trans (triplePorts a b c hab hac hbc)) _ hb

end AmplitudeNorm.CoherentPencilRecovery
