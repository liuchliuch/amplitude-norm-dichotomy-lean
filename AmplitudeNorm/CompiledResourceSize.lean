import AmplitudeNorm.RealCompiledResource

/-! Exact and linear resource accounting for the actual prepared-and-extracted
forward circuits, independent of approximation depth. -/
namespace AmplitudeNorm.CompiledResourceSize
open PhysicalCompilerWord CompilerResourceExtraction

 theorem compiled_extraction_length {G : Library} {k a b t : ℕ}
    (letters : Fin t → Gadget G k k) (D : Gadget G (k+a) b)
    (x : Bits k) (w : List (Fin t)) :
    (attachExtract ((compile letters w).pinInput x) D).circuit.length =
      (w.map (fun i => (letters i).circuit.length)).sum + D.circuit.length := by
  rw [attachExtract_length, Gadget.pinInput_length, compile_length]

 theorem compiled_extraction_linear_size {G : Library} {k a b t : ℕ}
    (letters : Fin t → Gadget G k k) (D : Gadget G (k+a) b) :
    ∃ L W : ℕ, ∀ x : Bits k, ∀ w : List (Fin t),
      (attachExtract ((compile letters w).pinInput x) D).circuit.length ≤
        L * w.length + D.circuit.length ∧
      (attachExtract ((compile letters w).pinInput x) D).width ≤
        W * w.length + (k + a + D.width) := by
  let L := ∑ i, (letters i).circuit.length
  let W := ∑ i, (letters i).width
  have hL : ∀ i, (letters i).circuit.length ≤ L := fun i =>
    Finset.single_le_sum (f := fun j => (letters j).circuit.length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hW : ∀ i, (letters i).width ≤ W := fun i =>
    Finset.single_le_sum (f := fun j => (letters j).width) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨L, W, ?_⟩
  intro x w
  constructor
  · rw [attachExtract_length, Gadget.pinInput_length]
    exact Nat.add_le_add_right (compile_length_bound letters L hL w) _
  · have hw : (w.map (fun i => (letters i).width)).sum ≤ W * w.length := by
      induction w with
      | nil => simp
      | cons i w ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; nlinarith [hW i]
    change ((compile letters w).width + a) + D.width ≤ _
    rw [compile_width]
    omega

end AmplitudeNorm.CompiledResourceSize
