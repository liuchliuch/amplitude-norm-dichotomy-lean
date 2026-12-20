import AmplitudeNorm.CoherentPencilRecoveryOrderedPhysical

/-! The ordered native two-input block has the free input penultimate and
live input last, exactly as the generic inverse source expects. -/
noncomputable section
namespace AmplitudeNorm.CoherentReversiblePencilRecovery
open CoherentPencilRecovery CircuitTensor CompactUnary

 theorem join_pair_eq_join_snoc {m : ℕ} (v : Bits m) (a b : Bool) :
    join (n := m) (m := 2) v (retainedBits a b ∘ finTwoEquiv) =
      join (n := m+1) (m := 1) (Fin.snoc v a) (fun _ => b) := by
  have he : retainedBits a b ∘ finTwoEquiv = Fin.snoc (fun _ : Fin 1 => a) b := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  simp only [join,Fin.append_snoc,Fin.append_right_eq_snoc]

 theorem orderedPencilTensor_as_source {n m : ℕ} (U : QMatrix n)
    (I O : Fin (m+2) ≃ Fin n) (a b c : Bool) (s : (Fin (m+1) ⊕ Fin m) → Bool) :
    orderedPencilTensor U I O a b c s =
      orderedUnitary U I O
        (join (n := m+1) (m := 1) (fun i : Fin (m+1) => s (.inl i)) (fun _ : Fin 1 => c))
        (join (n := m+1) (m := 1) (Fin.snoc (fun i : Fin m => s (.inr i)) a) (fun _ : Fin 1 => b)) := by
  rw [orderedPencilTensor_orderedUnitary,join_pair_eq_join_snoc]

end AmplitudeNorm.CoherentReversiblePencilRecovery
