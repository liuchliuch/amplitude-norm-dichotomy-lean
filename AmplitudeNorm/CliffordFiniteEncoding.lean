import AmplitudeNorm.MonomialMachineTransition

/-! Finite hardcoded tables with literal binary-rank encodings and actual
TM2 lookup. Empty alphabets are allowed. -/
noncomputable section
namespace AmplitudeNorm.CliffordFiniteEncoding
open PlanarHom Complexity ArithmeticCircuitPrimitives RelationalOracle

variable (α : Type) [Fintype α]
local instance : DecidableEq α := Classical.decEq α

def encoding : BitEncoding α where
  encode a := BitEncoding.nat.encode (Fintype.equivFin α a).val
  decode bits := BitEncoding.nat.decode bits |>.bind (fun n =>
    if h : n < Fintype.card α then some ((Fintype.equivFin α).symm ⟨n,h⟩) else none)
  decode_encode a := by
    rw [BitEncoding.decode_encode]
    simp only [Option.bind_some,dite_eq_left (Fintype.equivFin α a).isLt]
    exact congrArg some ((Fintype.equivFin α).symm_apply_apply a)

theorem fp_test (a : α) : FP (encoding α) BitEncoding.bool (fun b => decide (b=a)) := by
  classical
  have hv := fp_code_view (encoding α) BitEncoding.nat
    (fun b => (Fintype.equivFin α b).val) (fun _ => rfl)
  have ht := (hv.pair (fp_const (encoding α) BitEncoding.nat (Fintype.equivFin α a).val)).comp
    NatListSumMachines.fp_equal
  exact ht.congr (fun b => by
    simp only [Function.comp_apply]
    congr 1
    apply propext
    exact Fin.val_injective.eq_iff.trans (Fintype.equivFin α).injective.eq_iff)

theorem fp_lookup {β : Type} (e : BitEncoding β) (f : α → β) (d : β) : FP (encoding α) e f := by
  classical
  have h (s : Finset α) : FP (encoding α) e (fun a => if a ∈ s then f a else d) := by
    induction s using Finset.induction_on with
    | empty => simpa using fp_const (encoding α) e d
    | @insert a s ha ih =>
      exact ((fp_test α a).ite (fp_const _ _ (f a)) ih).congr
        (fun b => by by_cases hb : b=a <;> simp [hb])
  simpa using h Finset.univ

def codeBound : ℕ := Finset.univ.sup (fun a : α => ((encoding α).encode a).length)
theorem code_length_le (a : α) : ((encoding α).encode a).length ≤ codeBound α :=
  Finset.le_sup (f := fun a => ((encoding α).encode a).length) (Finset.mem_univ a)

end AmplitudeNorm.CliffordFiniteEncoding
