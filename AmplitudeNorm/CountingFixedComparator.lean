import AmplitudeNorm.CountingComparator
import PlanarHom.CountingCookLevinRegularBlocks
import PlanarHom.BinaryGcdBits

/-! A fixed-size, little-endian NOR comparator. The fixed block positions admit
an actual range/map/flatten compiler without exponentially expanding addresses. -/
namespace AmplitudeNorm.CountingFixedComparator
open PlanarHom.CountingCookLevin PlanarHom.BinaryArithmetic

def lowValue (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => lowValue f n + if f n then 2^n else 0

 theorem lowValue_lt (f : ℕ → Bool) (n : ℕ) : lowValue f n < 2^n := by
  induction n with
  | zero => simp [lowValue]
  | succ n ih => simp only [lowValue, pow_succ]; split <;> omega

 theorem lowValue_congr {f g : ℕ → Bool} (n : ℕ) (h : ∀ i < n, f i = g i) :
    lowValue f n = lowValue g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lowValue, lowValue, ih (fun i hi => h i (by omega)), h n (by omega)]

 theorem lowValue_head (f : ℕ → Bool) (n : ℕ) :
    lowValue f (n+1) = (if f 0 then 1 else 0) + 2*lowValue (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [lowValue]
  | succ n ih =>
    rw [lowValue, ih, lowValue, pow_succ]
    cases f (n+1) <;> simp
    all_goals omega

 theorem lowValue_readBit (xs : List Bool) (n : ℕ) (h : xs.length ≤ n) :
    lowValue (readBit xs) n = bitValue xs := by
  induction n generalizing xs with
  | zero => have hx : xs = [] := List.length_eq_zero_iff.mp (by omega); subst xs; rfl
  | succ n ih =>
    rw [lowValue_head]
    cases xs with
    | nil =>
      have he : (fun i => readBit [] (i+1)) = readBit [] := rfl
      rw [he, ih [] (by simp)]
      rfl
    | cons b xs =>
      have he : (fun i => readBit (b::xs) (i+1)) = readBit xs := by
        funext i; simp [readBit]
      rw [he, ih xs (by simpa using Nat.le_of_succ_le_succ h)]
      simp [readBit, bitValue]

 theorem lowValue_witness {n : ℕ} (w : Bits n) :
    lowValue (fun i => readBit (List.ofFn w) (n-1-i)) n = CountingComparator.value w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lowValue, CountingComparator.value]
    have he : lowValue (fun i => readBit (List.ofFn w) (n+1-1-i)) n =
        lowValue (fun i => readBit (List.ofFn (fun j => w j.succ)) (n-1-i)) n := by
      apply lowValue_congr
      intro i hi
      rw [List.ofFn_succ]
      have hn : n+1-1-i = (n-1-i)+1 := by omega
      rw [hn]
      simp only [readBit, List.getElem?_cons_succ]
    rw [he, ih]
    simp [readBit, Nat.add_comm]

 theorem compare_step (n a b : ℕ) (x y : Bool) (ha : a < 2^n) (hb : b < 2^n) :
    (if y then !x || decide (a < b) else !x && decide (a < b)) =
      decide (a + (if x then 2^n else 0) < b + (if y then 2^n else 0)) := by
  cases x <;> cases y <;> simp <;> omega

/-- Each stage has 23 NOR gates and therefore 92 fresh store registers. -/
def block (high : Bool) (start a previous : ℕ) : NorGates :=
  (CountingComparator.template high).regularBlock 23 start ![a, previous]

@[simp] theorem block_length (high : Bool) (start a previous : ℕ) :
    (block high start a previous).length = 23 := by
  apply Expr.regularBlock_length
  rw [Expr.copyOutput_gates]
  have h := CountingComparator.template_gates high
  omega

 theorem block_correct (high : Bool) (xs : List Bool) (a previous : ℕ)
    (ha : a < xs.length) (hp : previous < xs.length) :
    readBit (runNor (block high xs.length a previous) xs) (xs.length+88) =
      if high then !readBit xs a || readBit xs previous
      else !readBit xs a && readBit xs previous := by
  have h := (CountingComparator.template high).regularBlock_correct 23 ![a,previous] xs
    (by rw [Expr.copyOutput_gates]; have := CountingComparator.template_gates high; omega)
    (by intro i; fin_cases i <;> assumption)
  have he : (fun i : Fin 2 => readBit xs (![a,previous] i)) =
      ![readBit xs a, readBit xs previous] := by funext i; fin_cases i <;> rfl
  rw [he, CountingComparator.template_eval] at h
  exact h

 def output (start zeroAddr n : ℕ) : ℕ := if n = 0 then zeroAddr else start+92*(n-1)+88

 def chain (n start zeroAddr : ℕ) (ρ : ℕ → ℕ) (bits : List Bool) : NorGates :=
  (List.range n).flatMap (fun i => block (readBit bits i) (start+92*i) (ρ i)
    (output start zeroAddr i))

@[simp] theorem chain_zero (start zeroAddr : ℕ) (ρ : ℕ → ℕ) (bits : List Bool) :
    chain 0 start zeroAddr ρ bits = [] := rfl

 theorem chain_succ (n start zeroAddr : ℕ) (ρ : ℕ → ℕ) (bits : List Bool) :
    chain (n+1) start zeroAddr ρ bits = chain n start zeroAddr ρ bits ++
      block (readBit bits n) (start+92*n) (ρ n) (output start zeroAddr n) := by
  simp [chain, List.range_succ]

@[simp] theorem chain_length (n start zeroAddr : ℕ) (ρ : ℕ → ℕ) (bits : List Bool) :
    (chain n start zeroAddr ρ bits).length = 23*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain_succ, List.length_append, ih, block_length]; omega

 theorem output_bound (start zeroAddr n : ℕ) (hz : zeroAddr < start) :
    output start zeroAddr n < start+92*n := by
  unfold output
  split_ifs <;> omega

 theorem chain_correct (n zeroAddr : ℕ) (xs : List Bool) (ρ : ℕ → ℕ) (bits : List Bool)
    (hz : zeroAddr < xs.length) (hzero : readBit xs zeroAddr = false)
    (hρ : ∀ i < n, ρ i < xs.length) :
    readBit (runNor (chain n xs.length zeroAddr ρ bits) xs)
      (output xs.length zeroAddr n) =
      decide (lowValue (fun i => readBit xs (ρ i)) n < lowValue (readBit bits) n) := by
  induction n with
  | zero => simp [output, lowValue, hzero]
  | succ n ih =>
    have hp := ih (fun i hi => hρ i (by omega))
    let ys := runNor (chain n xs.length zeroAddr ρ bits) xs
    have hlen : ys.length = xs.length+92*n := by simp [ys]; omega
    have ha : ρ n < ys.length := by rw [hlen]; have := hρ n (by omega); omega
    have hb : output xs.length zeroAddr n < ys.length := by rw [hlen]; exact output_bound _ _ _ hz
    have ht := block_correct (readBit bits n) ys (ρ n) (output xs.length zeroAddr n) ha hb
    rw [chain_succ, runNor_append]
    change readBit (runNor (block _ _ _ _) ys) _ = _
    rw [← hlen]
    have ho : output xs.length zeroAddr (n+1) = ys.length+88 := by simp [output, hlen]
    rw [ho, ht]
    rw [show readBit ys (ρ n) = readBit xs (ρ n) from
      runNor_read_old _ _ _ (hρ n (by omega)), hp]
    exact compare_step n _ _ _ _ (lowValue_lt _ _) (lowValue_lt _ _)

/-- Overflow is tested by the *length* of the canonical threshold word. -/
def emit (n k start zeroAddr : ℕ) : CountingComparator.Code :=
  if n < (Computability.encodeNat k).length then ⟨[(zeroAddr,zeroAddr)], start⟩ else
    ⟨chain n start zeroAddr (fun i => n-1-i) (Computability.encodeNat k), output start zeroAddr n⟩

 theorem emit_size (n k start zeroAddr : ℕ) : (emit n k start zeroAddr).gates.length ≤ 23*n+1 := by
  unfold emit; split_ifs <;> simp

 theorem emit_output_bound (n k start zeroAddr : ℕ) (hz : zeroAddr < start) :
    (emit n k start zeroAddr).output < start+4*(emit n k start zeroAddr).gates.length := by
  unfold emit
  split_ifs
  · simp
  · simpa only [chain_length, ← Nat.mul_assoc] using output_bound start zeroAddr n hz

 theorem emit_correct (n k zeroAddr : ℕ) (xs : List Bool) (w : Bits n)
    (hz : zeroAddr < xs.length) (hzero : readBit xs zeroAddr = false)
    (hn : n ≤ xs.length) (hw : ∀ i : Fin n, readBit xs i.val = w i) :
    readBit (runNor (emit n k xs.length zeroAddr).gates xs)
      (emit n k xs.length zeroAddr).output = decide (CountingComparator.value w < k) := by
  unfold emit
  split_ifs with h
  · have hk : 2^n ≤ k := by
      rw [encodeNat_length] at h
      have hnot : ¬ k < 2^n := by simpa only [← Nat.size_le, not_le] using h
      omega
    rw [runNor_single, norStep_read_output, hzero]
    simp [show CountingComparator.value w < k from (CountingComparator.value_lt w).trans_le hk]
  · have hk : (Computability.encodeNat k).length ≤ n := by omega
    have hc := chain_correct n zeroAddr xs (fun i => n-1-i) (Computability.encodeNat k)
      hz hzero (by intro i hi; omega)
    rw [lowValue_readBit _ _ hk, bitValue_encodeNat] at hc
    have he : lowValue (fun i => readBit xs (n-1-i)) n = CountingComparator.value w := by
      rw [← lowValue_witness w]
      apply lowValue_congr
      intro i hi
      have hj : n-1-i < n := by omega
      rw [hw ⟨n-1-i,hj⟩]
      simp [readBit, hj]
    rwa [he] at hc

end AmplitudeNorm.CountingFixedComparator
