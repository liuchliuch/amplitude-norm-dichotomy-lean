import AmplitudeNorm.CountingFixedComparatorMachine

/-! A polynomial-time source emitter for the selector and fixed-block comparator,
with a proof of the exact Boolean predicate on every input assignment. -/
namespace AmplitudeNorm.ShiftedCountingSource
open PlanarHom.CountingCookLevin Counting.CookLevin
open ShiftedCountingPredicate (relocate relocate_length baseLength formulaOutput formulaOutput_bound
  selectorTemplate selectorTemplate_gates selectorTemplate_eval base_eval)

def comparator (c : Instance) (k : ℕ) : CountingComparator.Code :=
  CountingFixedComparator.emit c.arity k (baseLength c) (c.arity+2)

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
    (shifted c k).gates.length ≤ c.gates.length + 23*c.arity+14 := by
  have hb := CountingFixedComparator.emit_size c.arity k (baseLength c) (c.arity+2)
  simp only [shifted, Instance.gates, List.length_append, relocate_length, Expr.emit_length,
    selectorTemplate_gates]
  change c.gates.length + (comparator c k).gates.length + 13 ≤ c.gates.length + 23*c.arity+14
  change (comparator c k).gates.length ≤ _ at hb
  omega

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
  have hcmp := CountingFixedComparator.emit_correct c.arity k (c.arity+2) xs w
    (by rw [hlen]; unfold baseLength; omega) hzero
    (by rw [hlen]; unfold baseLength; omega) hρ
  rw [hlen] at hcmp
  change readBit (runNor (comparator c k).gates xs) (comparator c k).output = _ at hcmp
  let ys := runNor (comparator c k).gates xs
  have hleny : ys.length = nextLength c k := by simp [ys, nextLength, hlen]
  have hbound : (comparator c k).output < nextLength c k := by
    exact CountingFixedComparator.emit_output_bound c.arity k (baseLength c) (c.arity+2)
      (by unfold baseLength; omega)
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


theorem eval_eq (c : Instance) (k : ℕ) (z : Bits (c.arity+1)) :
    (shifted c k).eval (List.ofFn z) = (ShiftedCountingPredicate.shifted c k).eval (List.ofFn z) := by
  rw [List.ofFn_succ', List.concat_eq_append]
  rw [instance_eval, ShiftedCountingPredicate.instance_eval]

end AmplitudeNorm.ShiftedCountingSource
