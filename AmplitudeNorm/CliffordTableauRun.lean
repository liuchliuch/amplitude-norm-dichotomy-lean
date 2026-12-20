import AmplitudeNorm.CliffordTableau
import PlanarHom.ListFlattenMachines

/-! Polynomial bit-time Pauli evolution along a variable circuit. Prefix sizes
are proved for the actual framed list code, including arbitrary malformed input. -/
noncomputable section
namespace AmplitudeNorm.CliffordTableauRun
open CliffordTableau
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open RelationalOracle ListFlattenMachines
variable (G : Library) (D : DiagonalUnaryFrame)
variable (hD : ∀ g, IsClifford (D.conjugate (G.matrix g)))

def run (gs : List RawGate) (s : RawLabel) : RawLabel := gs.foldl (step G D hD) s

def physicalRun {n : ℕ} (C : Circuit G n) (l : Label n) : Label n :=
  C.foldl (fun l p => physicalStep G D hD p l) l

theorem physicalRun_correct {n : ℕ} (C : Circuit G n) (l : Label n) :
    matrix (physicalRun G D hD C l) =
      C.frameEval D * matrix l * (C.frameEval D).conjTranspose := by
  induction C generalizing l with
  | nil => simp [physicalRun, Circuit.frameEval]
  | cons p ps ih =>
    change matrix (physicalRun G D hD ps (physicalStep G D hD p l)) = _
    rw [ih, physicalStep_correct]
    simp only [Circuit.frameEval, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem run_physical {n : ℕ} (C : Circuit G n) (l : Label n) :
    run G D hD (C.map gateRaw) (encodeLabel l) = encodeLabel (physicalRun G D hD C l) := by
  induction C generalizing l with
  | nil => rfl
  | cons p ps ih =>
    change run G D hD (ps.map gateRaw) (step G D hD (encodeLabel l) (gateRaw p)) = _
    rw [step_physical, ih]
    rfl

theorem run_sizes (gs : List RawGate) (s : RawLabel) :
    (run G D hD gs s).1.length = s.1.length ∧
    (run G D hD gs s).2.1.length = s.2.1.length ∧
    ((run G D hD gs s).2.2 = s.2.2 ∨ (run G D hD gs s).2.2 < 4) := by
  induction gs generalizing s with
  | nil => simp [run]
  | cons g gs ih =>
    change (run G D hD gs (step G D hD s g)).1.length = _ ∧ _
    have hs := selectRows_sizes G D hD Finset.univ.toList s g
    change (step G D hD s g).1.length = _ ∧ _ at hs
    have hr := ih (step G D hD s g)
    refine ⟨hr.1.trans hs.1,hr.2.1.trans hs.2.1,?_⟩
    change (run G D hD gs (step G D hD s g)).2.2 = s.2.2 ∨
      (run G D hD gs (step G D hD s g)).2.2 < 4
    rcases hr.2.2 with h | h
    · rw [h]; exact hs.2.2
    · exact Or.inr h

theorem bool_list_code_length (xs : List Bool) :
    (BitEncoding.bool.list.encode xs).length =
      2 * (BitEncoding.nat.encode xs.length).length + 1 + 3 * xs.length := by
  simp [BitEncoding.list, BitEncoding.frames_length, List.map_map,
    Function.comp_def, BitEncoding.bool]
  omega

theorem run_code_length (gs : List RawGate) (s : RawLabel) :
    (rawLabelEncoding.encode (run G D hD gs s)).length ≤
      (rawLabelEncoding.encode s).length + 3 := by
  have hs := run_sizes G D hD gs s
  have hp : (BitEncoding.nat.encode (run G D hD gs s).2.2).length ≤
      (BitEncoding.nat.encode s.2.2).length + 3 := by
    rcases hs.2.2 with h | h
    · rw [h]; omega
    · have hh (k : ℕ) (hk : k < 4) : (BitEncoding.nat.encode k).length ≤ 3 := by
        interval_cases k <;> decide
      have := hh _ h
      omega
  simp only [rawLabelEncoding, BitEncoding.prod_length, bool_list_code_length, hs.1, hs.2.1]
  omega

/-- Genuine TM2 circuit iteration with linear intermediate code-size overhead. -/
theorem fp_run : FP (rawLabelEncoding.prod rawGateCodec.list) rawLabelEncoding
    (fun p => run G D hD p.2 p.1) := by
  apply ListFoldMachines.fp_foldl rawGateCodec rawLabelEncoding (step G D hD) (fp_step G D hD)
    (Polynomial.X + Polynomial.C 3)
  intro s gs i hi
  have h := run_code_length G D hD (gs.take i) s
  change (rawLabelEncoding.encode (run G D hD (gs.take i) s)).length ≤ _
  simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,BitEncoding.prod_length]
  omega

def evolve (p : List RawGate × List RawLabel) : List RawLabel :=
  p.2.map (fun l => run G D hD p.1 l)

/-- A variable number of variable-width tableau rows can all be evolved in
polynomial bit time. No full computational-basis state vector is allocated. -/
theorem fp_evolve : FP (rawGateCodec.list.prod rawLabelEncoding.list)
    rawLabelEncoding.list (evolve G D hD) := by
  have hrow : FP (rawGateCodec.list.prod rawLabelEncoding) rawLabelEncoding
      (fun p => run G D hD p.1 p.2) :=
    ((fp_snd rawGateCodec.list rawLabelEncoding).pair
      (fp_fst rawGateCodec.list rawLabelEncoding)).comp (fp_run G D hD)
  exact ListContextMachines.fp_mapWithContext rawGateCodec.list rawLabelEncoding rawLabelEncoding
    (fun p => run G D hD p.1 p.2) hrow

theorem evolve_physical {n : ℕ} (C : Circuit G n) (ls : List (Label n)) :
    evolve G D hD (C.map gateRaw,ls.map encodeLabel) =
      (ls.map (physicalRun G D hD C)).map encodeLabel := by
  simp [evolve, List.map_map, Function.comp_def, run_physical]

end AmplitudeNorm.CliffordTableauRun
