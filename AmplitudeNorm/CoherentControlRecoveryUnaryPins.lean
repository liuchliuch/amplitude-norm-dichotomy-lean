import AmplitudeNorm.CoherentControlRecoveryOrderedPositions

/-! Literal unary slices of a full circuit column use the same circuit,
computational input and final-only computational pins on all other outputs. -/
noncomputable section
namespace AmplitudeNorm.CoherentControlRecovery
open CircuitTensor

def unaryPort {n : ℕ} (j : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => j,fun a b _ => Subsingleton.elim a b⟩

theorem splitAt_change_bit {n : ℕ} (j : Fin (n+1)) (a b : Bool) (s : Bits n)
    (k : Fin (n+1)) (hk : k ≠ j) : splitAt j (a,s) k=splitAt j (b,s) k := by
  let e : Equiv.Perm (Fin (n+1)) := Equiv.swap j (Fin.last n)
  have hn : e k ≠ Fin.last n := by
    intro he
    have hj : e j=Fin.last n := Equiv.swap_apply_left _ _
    exact hk (e.injective (he.trans hj.symm))
  obtain ⟨l,hl⟩ := Fin.eq_castSucc_of_ne_last hn
  change join s (fun _ => a) (e k)=join s (fun _ => b) (e k)
  rw [← hl]
  exact (congrFun (join_left s (fun _ : Fin 1 => a)) l).trans
    (congrFun (join_left s (fun _ : Fin 1 => b)) l).symm

theorem fill_unary_split {n : ℕ} (j : Fin (n+1)) (a : Bool) (s : Bits n) (y : Bits 1) :
    fillPorts (unaryPort j) (splitAt j (a,s)) y=splitAt j (y 0,s) := by
  funext k
  by_cases hk : k=j
  · subst k
    exact (fillPorts_on_port (unaryPort j) (splitAt j (a,s)) y 0).trans (splitAt_bit j (y 0,s)).symm
  · rw [fillPorts_off_port]
    · exact splitAt_change_bit j a (y 0) s k hk
    · rintro ⟨i,hi⟩
      exact hk hi.symm

def unaryColumnGadget {G : Library} {n : ℕ} (C : Circuit G (n+1))
    (j : Fin (n+1)) (x : Bits (n+1)) (s : Bits n) : Gadget G 0 1 where
  width := n+1
  circuit := C
  inputPorts := emptyPorts (n+1)
  outputPorts := unaryPort j
  initialBits := x
  finalBits := splitAt j (false,s)

theorem unaryColumnGadget_matrix {G : Library} {n : ℕ} (C : Circuit G (n+1))
    (j : Fin (n+1)) (x : Bits (n+1)) (s : Bits n) (y : Bits 1) (z : Bits 0) :
    (unaryColumnGadget C j x s).matrix y z=C.eval (splitAt j (y 0,s)) x := by
  simp only [Gadget.matrix,unaryColumnGadget,fill_empty,fill_unary_split]
  rfl

/-- Every unary preparation of a positive-width circuit is exactly one of
these slices, including its original scalar and all private output pins. -/
theorem unaryGadget_matrix_as_slice {G : Library} {n : ℕ}
    (C : Circuit G (n+1)) (ip : Fin 0 ↪ Fin (n+1)) (op : Fin 1 ↪ Fin (n+1))
    (x f : Bits (n+1)) (y : Bits 1) (z : Bits 0) :
    (Gadget.mk (n+1) C ip op x f).matrix y z=
      C.eval (splitAt (op 0) (y 0,((splitAt (op 0)).symm f).2)) x := by
  have hip : ip=emptyPorts (n+1) := by ext i; exact Fin.elim0 i
  have hop : op=unaryPort (op 0) := by
    ext i
    exact congrArg Fin.val (congrArg op (Subsingleton.elim i 0))
  have hf : f=splitAt (op 0) (((splitAt (op 0)).symm f).1,((splitAt (op 0)).symm f).2) :=
    ((splitAt (op 0)).apply_symm_apply f).symm
  simp only [Gadget.matrix]
  rw [hip,fill_empty]
  change C.eval (fillPorts op f y) x=_
  congr 1
  conv_lhs => rw [hop,hf]
  exact fill_unary_split _ _ _ _

end AmplitudeNorm.CoherentControlRecovery
