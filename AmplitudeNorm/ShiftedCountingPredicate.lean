import AmplitudeNorm.CountingComparator
import AmplitudeNorm.ReversiblePhysicalCompiler

/-! An explicit shared-register Boolean program for the selector and shifted
counting predicate. All emitted gates are subsequently compiled by the proved
literal reversible compiler. -/
namespace AmplitudeNorm.ShiftedCountingPredicate
open PlanarHom.CountingCookLevin Counting.CookLevin

/-- Inserting the selector after the original witness shifts all later addresses. -/
def shiftAddress (n a : ℕ) : ℕ := if a < n then a else a+1

def relocate (n : ℕ) (gs : NorGates) : NorGates :=
  gs.map (fun p => (shiftAddress n p.1, shiftAddress n p.2))

@[simp] theorem relocate_length (n : ℕ) (gs : NorGates) :
    (relocate n gs).length = gs.length := by simp [relocate]

theorem read_insert (pre suf : List Bool) (b : Bool) (a : ℕ) :
    readBit (pre ++ b :: suf) (shiftAddress pre.length a) = readBit (pre ++ suf) a := by
  unfold shiftAddress readBit
  by_cases h : a < pre.length
  · simp [h, List.getElem?_append_left h]
  · rw [ite_eq_right h, List.getElem?_append_right (by omega),
      List.getElem?_append_right (Nat.le_of_not_gt h)]
    have he : a+1-pre.length = (a-pre.length)+1 := by omega
    simp [he]

theorem runNor_insert (gs : NorGates) (pre suf : List Bool) (b : Bool) :
    ∃ final, runNor gs (pre ++ suf) = pre ++ final ∧
      runNor (relocate pre.length gs) (pre ++ b :: suf) = pre ++ b :: final := by
  induction gs generalizing suf with
  | nil => exact ⟨suf, rfl, rfl⟩
  | cons p ps ih =>
    let ext := List.ofFn (PlanarHom.ParsimoniousNorOneInThree.extension
      (readBit (pre ++ suf) p.1) (readBit (pre ++ suf) p.2))
    have h := ih (suf ++ ext)
    rcases h with ⟨final, hold, hnew⟩
    refine ⟨final, ?_, ?_⟩
    · simpa [runNor, norStep, ext, List.append_assoc] using hold
    · simpa [relocate, runNor, norStep, read_insert, ext, List.append_assoc] using hnew

/-- An invalid source output remains false after later gates are appended. -/
def formulaOutput (c : Instance) : ℕ :=
  if c.output < c.arity+4+4*c.gates.length then shiftAddress c.arity c.output else c.arity+2

def baseLength (c : Instance) : ℕ := c.arity+5+4*c.gates.length

theorem formulaOutput_bound (c : Instance) : formulaOutput c < baseLength c := by
  unfold formulaOutput baseLength shiftAddress
  split_ifs <;> omega

def selectorTemplate : Expr (Fin 3) :=
  let left := Expr.nor (.var 0) (.nor (.var 1) (.var 1))
  let right := Expr.nor (.nor (.var 0) (.var 0)) (.nor (.var 2) (.var 2))
  let both := Expr.nor left right
  .nor both both

@[simp] theorem selectorTemplate_gates : selectorTemplate.gates = 13 := rfl

theorem selectorTemplate_eval (u f l : Bool) :
    selectorTemplate.eval ![u,f,l] = ((!u && f) || (u && l)) := by
  cases u <;> cases f <;> cases l <;> rfl

def comparator (c : Instance) (k : ℕ) : CountingComparator.Code :=
  CountingComparator.emit c.arity k (baseLength c) (c.arity+2) (fun i => i.val)

def nextLength (c : Instance) (k : ℕ) : ℕ :=
  baseLength c + 4 * (comparator c k).gates.length

def selectorAddresses (c : Instance) (k : ℕ) : Fin 3 → ℕ :=
  ![c.arity, formulaOutput c, (comparator c k).output]

/-- The actual shared-register NOR instance on n original bits and one selector. -/
def shifted (c : Instance) (k : ℕ) : Instance :=
  (c.arity+1,
    (relocate c.arity c.gates ++ (comparator c k).gates ++
      selectorTemplate.emit (nextLength c k) (selectorAddresses c k),
     selectorTemplate.output (nextLength c k) (selectorAddresses c k)))

@[simp] theorem instance_arity (c : Instance) (k : ℕ) : (shifted c k).arity = c.arity+1 := rfl

theorem instance_gate_bound (c : Instance) (k : ℕ) :
    (shifted c k).gates.length ≤ c.gates.length + 5*c.arity+14 := by
  have hb := CountingComparator.emit_size c.arity k (baseLength c) (c.arity+2) (fun i => i.val)
  simp only [shifted, Instance.gates, List.length_append, relocate_length, Expr.emit_length,
    selectorTemplate_gates]
  change c.gates.length + (comparator c k).gates.length + 13 ≤ c.gates.length + 5*c.arity+14
  change (comparator c k).gates.length ≤ _ at hb
  omega

theorem base_eval (c : Instance) (w : Bits c.arity) (u : Bool) :
    readBit (runNor (relocate c.arity c.gates)
      (Instance.initial (List.ofFn w ++ [u]))) (formulaOutput c) = c.eval (List.ofFn w) := by
  obtain ⟨final,hold,hnew⟩ := runNor_insert c.gates (List.ofFn w)
    [true,false,false,false] u
  simp only [List.length_ofFn] at hnew
  have hi : Instance.initial (List.ofFn w ++ [u]) =
      List.ofFn w ++ u :: [true,false,false,false] := by simp [Instance.initial, List.append_assoc]
  rw [hi, hnew]
  unfold formulaOutput
  split_ifs with h
  · have hv := read_insert (List.ofFn w) final u c.output
    simp only [List.length_ofFn] at hv
    rw [hv]
    exact congrArg (fun xs => readBit xs c.output) hold.symm
  · have hz : readBit (List.ofFn w ++ u :: final) (c.arity+2) = false := by
      rw [← hnew, runNor_read_old]
      · unfold readBit
        rw [List.getElem?_append_right (by simp)]
        simp
      · simp
    rw [hz]
    symm
    exact Instance.eval_out_of_range c (List.ofFn w) (by simpa using Nat.le_of_not_gt h)

theorem instance_eval (c : Instance) (k : ℕ) (w : Bits c.arity) (u : Bool) :
    (shifted c k).eval (List.ofFn w ++ [u]) =
      ((!u && c.eval (List.ofFn w)) || (u && decide (CountingComparator.value w < k))) := by
  let xs := runNor (relocate c.arity c.gates) (Instance.initial (List.ofFn w ++ [u]))
  have hlen : xs.length = baseLength c := by simp [xs, Instance.initial, baseLength]
  have hzero : readBit xs (c.arity+2) = false := by
    rw [runNor_read_old]
    · simp only [Instance.initial, readBit]
      rw [List.getElem?_append_right (by simp)]
      simp
    · simp [Instance.initial]
  have hρ : ∀ i : Fin c.arity, readBit xs i.val = w i := by
    intro i
    rw [runNor_read_old]
    · simp only [Instance.initial, readBit]
      rw [List.getElem?_append_left (by simp), List.getElem?_append_left (by simp)]
      simp
    · simp [Instance.initial]; omega
  have hcmp := CountingComparator.emit_correct c.arity k (c.arity+2) xs
    (fun i => i.val) (by rw [hlen]; unfold baseLength; omega) hzero
    (by intro i; rw [hlen]; unfold baseLength; omega)
  rw [hlen] at hcmp
  change readBit (runNor (comparator c k).gates xs) (comparator c k).output = _ at hcmp
  have hw : (fun i : Fin c.arity => readBit xs i.val) = w := funext hρ
  rw [hw] at hcmp
  let ys := runNor (comparator c k).gates xs
  have hleny : ys.length = nextLength c k := by simp [ys, nextLength, hlen]
  have hbound : (comparator c k).output < nextLength c k := by
    exact CountingComparator.emit_output_bound c.arity k (baseLength c) (c.arity+2)
      (fun i => i.val) (by unfold baseLength; omega) (by intro i; unfold baseLength; omega)
  have hs : ∀ i, selectorAddresses c k i < ys.length := by
    intro i
    rw [hleny]
    fin_cases i
    · change c.arity < nextLength c k
      unfold nextLength baseLength; omega
    · change formulaOutput c < nextLength c k
      have hb := formulaOutput_bound c
      unfold nextLength; omega
    · exact hbound
  have ht := selectorTemplate.emit_correct (selectorAddresses c k) ys hs
  rw [hleny] at ht
  change readBit (runNor ((relocate c.arity c.gates ++ (comparator c k).gates) ++
    selectorTemplate.emit (nextLength c k) (selectorAddresses c k))
    (Instance.initial (List.ofFn w ++ [u]))) _ = _
  rw [runNor_append, runNor_append]
  change readBit (runNor (selectorTemplate.emit (nextLength c k) (selectorAddresses c k)) ys)
    (selectorTemplate.output (nextLength c k) (selectorAddresses c k)) = _
  rw [ht]
  have he : (fun i => readBit ys (selectorAddresses c k i)) =
      ![u, c.eval (List.ofFn w), decide (CountingComparator.value w < k)] := by
    funext i
    fin_cases i
    · change readBit (runNor (comparator c k).gates xs) c.arity = u
      rw [runNor_read_old _ _ _ (by rw [hlen]; unfold baseLength; omega)]
      rw [runNor_read_old]
      · simp [Instance.initial, readBit]
      · simp [Instance.initial]
    · change readBit (runNor (comparator c k).gates xs) (formulaOutput c) = _
      rw [runNor_read_old _ _ _ (by rw [hlen]; exact formulaOutput_bound c)]
      exact base_eval c w u
    · exact hcmp
  rw [he, selectorTemplate_eval]

end AmplitudeNorm.ShiftedCountingPredicate
