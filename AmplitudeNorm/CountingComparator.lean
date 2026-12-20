import AmplitudeNorm.ReversibleBooleanCompiler

/-! A linear-size explicit NOR program for unsigned binary comparison, including
threshold zeroAddr and the full threshold 2^n. Composing with the literal reversible
compiler introduces no extra gate type. -/
namespace AmplitudeNorm.CountingComparator
open PlanarHom.CountingCookLevin

def value : {n : ℕ} → Bits n → ℕ
  | 0, _ => 0
  | n + 1, x => (if x 0 then 2 ^ n else 0) + value (fun i => x i.succ)

theorem value_lt {n : ℕ} (x : Bits n) : value x < 2 ^ n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have ht := ih (fun i => x i.succ)
    rw [value, pow_succ]
    split <;> omega

def template (high : Bool) : Expr (Fin 2) :=
  if high then
    let t := Expr.nor (.nor (.var 0) (.var 0)) (.var 1)
    .nor t t
  else .nor (.var 0) (.nor (.var 1) (.var 1))

theorem template_eval (high a b : Bool) :
    (template high).eval ![a,b] = if high then !a || b else !a && b := by
  cases high <;> cases a <;> cases b <;> rfl

theorem template_gates (high : Bool) : (template high).gates ≤ 5 := by
  cases high <;> decide

structure Code where
  gates : NorGates
  output : ℕ

/-- The first variable is the most significant bit. Fresh stores use the same
four-register layout as the genuine counting target. -/
def emit : (n : ℕ) → ℕ → ℕ → ℕ → (Fin n → ℕ) → Code
  | 0, k, start, zeroAddr, _ =>
      if 1 ≤ k then ⟨[(zeroAddr, zeroAddr)], start⟩ else ⟨[], zeroAddr⟩
  | n+1, k, start, zeroAddr, ρ =>
      if 2^(n+1) ≤ k then ⟨[(zeroAddr, zeroAddr)], start⟩ else
      let lo := emit n (if 2^n ≤ k then k-2^n else k) start zeroAddr (fun i => ρ i.succ)
      let next := start + 4 * lo.gates.length
      let e := template (decide (2^n ≤ k))
      let σ : Fin 2 → ℕ := ![ρ 0, lo.output]
      ⟨lo.gates ++ e.emit next σ, e.output next σ⟩

theorem emit_size (n k start zeroAddr : ℕ) (ρ : Fin n → ℕ) :
    (emit n k start zeroAddr ρ).gates.length ≤ 5 * n + 1 := by
  induction n generalizing k start with
  | zero => simp only [emit]; split <;> simp_all
  | succ n ih =>
    by_cases h : 2^(n+1) ≤ k
    · rw [emit, ite_eq_left h]; simp
    · rw [emit, ite_eq_right h]
      simp only [List.length_append, Expr.emit_length]
      have hlo := ih (if 2^n ≤ k then k-2^n else k) start (fun i => ρ i.succ)
      have ht := template_gates (decide (2^n ≤ k))
      omega

theorem emit_output_bound (n k start zeroAddr : ℕ) (ρ : Fin n → ℕ)
    (hz : zeroAddr < start) (hρ : ∀ i, ρ i < start) :
    (emit n k start zeroAddr ρ).output < start + 4 * (emit n k start zeroAddr ρ).gates.length := by
  induction n generalizing k start with
  | zero => simp only [emit]; split <;> simp_all
  | succ n ih =>
    by_cases h : 2^(n+1) ≤ k
    · rw [emit, ite_eq_left h]; simp
    · rw [emit, ite_eq_right h]
      have hlo := ih (if 2^n ≤ k then k-2^n else k) start (fun i => ρ i.succ) hz
        (fun i => hρ i.succ)
      have ht := (template (decide (2^n ≤ k))).output_bound
        (start + 4 * (emit n (if 2^n ≤ k then k-2^n else k) start zeroAddr
          (fun i => ρ i.succ)).gates.length)
        ![ρ 0, (emit n (if 2^n ≤ k then k-2^n else k) start zeroAddr
          (fun i => ρ i.succ)).output]
        (by
          intro i
          fin_cases i
          · change ρ 0 < _; have := hρ 0; omega
          · exact hlo)
      simpa [List.length_append, Expr.emit_length, Nat.mul_add, Nat.add_assoc] using ht

theorem comparison_step (n k v : ℕ) (b : Bool) (hv : v < 2^n) (_hk : k < 2^(n+1)) :
    (if decide (2^n ≤ k) then !b || decide (v < (if 2^n ≤ k then k-2^n else k))
      else !b && decide (v < (if 2^n ≤ k then k-2^n else k))) =
      decide ((if b then 2^n else 0) + v < k) := by
  by_cases h : 2^n ≤ k <;> cases b <;> simp [h]
  all_goals omega

theorem emit_correct (n k zeroAddr : ℕ) (xs : List Bool) (ρ : Fin n → ℕ)
    (hz : zeroAddr < xs.length) (hzero : readBit xs zeroAddr = false) (hρ : ∀ i, ρ i < xs.length) :
    readBit (runNor (emit n k xs.length zeroAddr ρ).gates xs)
      (emit n k xs.length zeroAddr ρ).output = decide (value (fun i => readBit xs (ρ i)) < k) := by
  induction n generalizing k xs with
  | zero =>
    simp only [emit, value]
    split_ifs with h
    · change readBit (runNor [(zeroAddr, zeroAddr)] xs) xs.length = decide (0 < k)
      rw [runNor_single, norStep_read_output, hzero]
      simp only [Bool.false_or, Bool.not_false]
      simp [show 0 < k by omega]
    · change readBit xs zeroAddr = decide (0 < k)
      rw [hzero]
      simp [show ¬0 < k by omega]
  | succ n ih =>
    by_cases h : 2^(n+1) ≤ k
    · rw [emit, ite_eq_left h]
      rw [runNor_single, norStep_read_output, hzero]
      simp only [Bool.false_or, Bool.not_false]
      simp [show value (fun i => readBit xs (ρ i)) < k from (value_lt _).trans_le h]
    · rw [emit, ite_eq_right h]
      let lo := emit n (if 2^n ≤ k then k-2^n else k) xs.length zeroAddr (fun i => ρ i.succ)
      have hlo := ih (if 2^n ≤ k then k-2^n else k) xs (fun i => ρ i.succ)
        hz hzero (fun i => hρ i.succ)
      have hbound := emit_output_bound n (if 2^n ≤ k then k-2^n else k) xs.length zeroAddr
        (fun i => ρ i.succ) hz (fun i => hρ i.succ)
      have hσ : ∀ i : Fin 2, (![ρ 0, lo.output] : Fin 2 → ℕ) i < (runNor lo.gates xs).length := by
        intro i; fin_cases i
        · change ρ 0 < _
          rw [runNor_length]
          have := hρ 0; omega
        · simpa [lo] using hbound
      have ht := (template (decide (2^n ≤ k))).emit_correct
        ![ρ 0, lo.output] (runNor lo.gates xs) hσ
      simp only [runNor_length] at ht
      rw [runNor_append]
      change readBit (runNor ((template (decide (2^n ≤ k))).emit
        (xs.length + 4 * lo.gates.length) ![ρ 0, lo.output]) (runNor lo.gates xs)) _ = _
      rw [ht]
      have he : (fun i => readBit (runNor lo.gates xs) (![ρ 0, lo.output] i)) =
          ![readBit xs (ρ 0), decide (value (fun i => readBit xs (ρ i.succ)) <
            (if 2^n ≤ k then k-2^n else k))] := by
        funext i; fin_cases i
        · exact runNor_read_old _ _ _ (hρ 0)
        · exact hlo
      rw [he, template_eval]
      exact comparison_step n k _ _ (value_lt _) (Nat.lt_of_not_ge h)

theorem value_head {n : ℕ} (x : Bits (n+1)) : x 0 = decide (2^n ≤ value x) := by
  have ht := value_lt (fun i => x i.succ)
  rw [value]
  cases hx : (x 0)
  · simpa using ht
  · simp

theorem value_injective (n : ℕ) : Function.Injective (@value n) := by
  induction n with
  | zero => intro x y _; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro x y h
    have hb : x 0 = y 0 := by rw [value_head x, value_head y, h]
    have ht : value (fun i => x i.succ) = value (fun i => y i.succ) := by
      simp only [value] at h
      rw [hb] at h
      exact Nat.add_left_cancel h
    have htail := ih ht
    funext i
    exact Fin.cases hb (fun j => congrFun htail j) i

def decode : (n : ℕ) → Fin (2^n) → Bits n
  | 0, _ => Fin.elim0
  | n+1, k => Fin.cases (decide (2^n ≤ k.val))
      (decode n ⟨k.val % 2^n, Nat.mod_lt _ (by positivity)⟩)

theorem value_decode (n : ℕ) (k : Fin (2^n)) : value (decode n k) = k.val := by
  induction n with
  | zero => have hk := k.isLt; simp [value] at *
  | succ n ih =>
    simp only [decode, value, Fin.cases_zero, Fin.cases_succ, ih]
    have hk : k.val < 2^n * 2 := by simpa only [pow_succ] using k.isLt
    by_cases h : 2^n ≤ k.val
    · simp only [h, decide_true, ↓reduceIte]
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)

/-- This is the concrete binary-value bijection, not an arbitrary enumeration. -/
def valueEquiv (n : ℕ) : Bits n ≃ Fin (2^n) where
  toFun x := ⟨value x, value_lt x⟩
  invFun := decode n
  left_inv x := value_injective n (value_decode n ⟨value x, value_lt x⟩)
  right_inv k := Fin.ext (value_decode n k)

theorem threshold_count (n k : ℕ) (hk : k ≤ 2^n) :
    Fintype.card {x : Bits n // value x < k} = k := by
  let e := (valueEquiv n).subtypeEquiv (p := fun x => value x < k)
    (q := fun i => i.val < k) (fun _ => Iff.rfl)
  exact (Fintype.card_congr e).trans (Fintype.card_fin_lt_of_le hk)

end AmplitudeNorm.CountingComparator
