import AmplitudeNorm.CoherentPencilRecoveryOrdered

/-! Independent input/output orders preserve original forward availability.
No boundary permutation is inserted as an additional native gate. -/
noncomputable section
namespace AmplitudeNorm.CoherentPencilRecovery
open CoherentControl CoherentControlRecovery CircuitTensor CompactUnary

def orderedUnitary {n m : ℕ} (U : QMatrix n) (I O : Fin (m+2) ≃ Fin n) : QMatrix (m+2) :=
  U.submatrix (fun y => y ∘ O.symm) (fun x => x ∘ I.symm)

theorem orderedUnitary_available {G : Library} {n m : ℕ}
    (U : QMatrix n) (hU : U ∈ rectangularClosure G n n)
    (I O : Fin (m+2) ≃ Fin n) :
    orderedUnitary U I O ∈ rectangularClosure G (m+2) (m+2) := by
  have hn : n=m+2 := by simpa using (Fintype.card_congr I).symm
  subst n
  exact orderedReindex_available O.symm I.symm U hU

theorem orderedUnitary_left_unitary {n m : ℕ} (U : QMatrix n)
    (hU : U.conjTranspose*U=1) (I O : Fin (m+2) ≃ Fin n) :
    (orderedUnitary U I O).conjTranspose*orderedUnitary U I O=1 := by
  have hn : n=m+2 := by simpa using (Fintype.card_congr I).symm
  subst n
  exact mul_eq_one_comm.mp (orderedReindex_unitary O.symm I.symm U (mul_eq_one_comm.mp hU))

theorem orderedPencilTensor_orderedUnitary {n m : ℕ} (U : QMatrix n)
    (I O : Fin (m+2) ≃ Fin n) (a b c : Bool) (s : (Fin (m+1) ⊕ Fin m) → Bool) :
    orderedPencilTensor U I O a b c s=
      orderedUnitary U I O (join (n := m+1) (m := 1) (fun i : Fin (m+1) => s (.inl i)) (fun _ : Fin 1 => c))
        (join (n := m) (m := 2) (fun i : Fin m => s (.inr i)) (retainedBits a b ∘ finTwoEquiv)) :=
  orderedPencilTensor_apply U I O a b c s

end AmplitudeNorm.CoherentPencilRecovery
