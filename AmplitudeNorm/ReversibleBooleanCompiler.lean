import AmplitudeNorm.BooleanResources
import Counting.CookLevin.Target

/-!
# Literal reversible Boolean gate-list compiler

Only X, CNOT and Toffoli are constructors. Reversal is a reversal of the emitted
list of involutive gates, not an additional physical inverse constructor.
-/
namespace AmplitudeNorm.ReversibleBooleanCompiler

inductive Gate (n : ℕ) where
  | flip (t : Fin n)
  | cx (c t : Fin n) (h : c ≠ t)
  | ccx (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)

namespace Gate

def apply {n : ℕ} : Gate n → Bits n → Bits n
  | .flip t, x => Function.update x t (!x t)
  | .cx c t _, x => Function.update x t (Bool.xor (x c) (x t))
  | .ccx a b t _ _ _, x => Function.update x t (Bool.xor (x a && x b) (x t))

@[simp] theorem apply_flip {n : ℕ} (t : Fin n) (x : Bits n) :
    (Gate.flip t).apply x = Function.update x t (!x t) := rfl
@[simp] theorem apply_cx {n : ℕ} (c t : Fin n) (h : c ≠ t) (x : Bits n) :
    (Gate.cx c t h).apply x = Function.update x t (Bool.xor (x c) (x t)) := rfl
@[simp] theorem apply_ccx {n : ℕ} (a b t : Fin n) (hab : a ≠ b)
    (hat : a ≠ t) (hbt : b ≠ t) (x : Bits n) :
    (Gate.ccx a b t hab hat hbt).apply x =
      Function.update x t (Bool.xor (x a && x b) (x t)) := rfl

def target {n : ℕ} : Gate n → Fin n
  | .flip t => t
  | .cx _ t _ => t
  | .ccx _ _ t _ _ _ => t

def Avoids {n : ℕ} (i : Fin n) : Gate n → Prop
  | .flip t => t ≠ i
  | .cx c t _ => c ≠ i ∧ t ≠ i
  | .ccx a b t _ _ _ => a ≠ i ∧ b ≠ i ∧ t ≠ i

@[simp] theorem apply_involutive {n : ℕ} (g : Gate n) (x : Bits n) :
    g.apply (g.apply x) = x := by
  cases g with
  | flip t =>
    funext i
    by_cases hi : i = t <;> simp [apply, hi]
  | cx c t h =>
    funext i
    by_cases hi : i = t <;> simp [apply, hi, h]
  | ccx a b t hab hat hbt =>
    funext i
    by_cases hi : i = t <;> simp [apply, hi, hat, hbt]

theorem apply_of_ne_target {n : ℕ} (g : Gate n) (x : Bits n)
    (i : Fin n) (h : i ≠ g.target) : g.apply x i = x i := by
  cases g <;> simp_all [apply, target]

theorem apply_at_avoided {n : ℕ} (g : Gate n) (x : Bits n)
    (i : Fin n) (h : g.Avoids i) : g.apply x i = x i := by
  apply apply_of_ne_target
  cases g <;> simp_all [Avoids, target, ne_comm]

theorem apply_update {n : ℕ} (g : Gate n) (x : Bits n)
    (i : Fin n) (v : Bool) (h : g.Avoids i) :
    g.apply (Function.update x i v) = Function.update (g.apply x) i v := by
  cases g <;> simp only [Avoids] at h
  all_goals
    funext j
    by_cases hji : j = i
    · subst j; simp_all [apply, ne_comm]
    · simp_all [apply, Function.update_apply, ne_comm]

end Gate

abbrev Program (n : ℕ) := List (Gate n)

def run {n : ℕ} : Program n → Bits n → Bits n
  | [], x => x
  | g :: gs, x => run gs (g.apply x)

@[simp] theorem run_nil {n : ℕ} (x : Bits n) : run [] x = x := rfl
@[simp] theorem run_cons {n : ℕ} (g : Gate n) (gs : Program n) (x : Bits n) :
    run (g :: gs) x = run gs (g.apply x) := rfl

@[simp] theorem run_append {n : ℕ} (C D : Program n) (x : Bits n) :
    run (C ++ D) x = run D (run C x) := by
  induction C generalizing x with
  | nil => rfl
  | cons g gs ih => exact ih _

@[simp] theorem run_reverse_cancel {n : ℕ} (C : Program n) (x : Bits n) :
    run C.reverse (run C x) = x := by
  induction C generalizing x with
  | nil => rfl
  | cons g gs ih => simp [List.reverse_cons, ih]

def Avoids {n : ℕ} (C : Program n) (i : Fin n) : Prop := ∀ g ∈ C, g.Avoids i

theorem run_at_avoided {n : ℕ} (C : Program n) (x : Bits n)
    (i : Fin n) (h : Avoids C i) : run C x i = x i := by
  induction C generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [run_cons, ih _ (fun q hq => h q (by simp [hq]))]
    exact g.apply_at_avoided x i (h g (by simp))

theorem run_update {n : ℕ} (C : Program n) (x : Bits n)
    (i : Fin n) (v : Bool) (h : Avoids C i) :
    run C (Function.update x i v) = Function.update (run C x) i v := by
  induction C generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [run_cons, g.apply_update x i v (h g (by simp)),
      ih _ (fun q hq => h q (by simp [hq]))]
    rfl

/-- The output flag is copied before the actual list is run in reverse. -/
def copyUncompute {n : ℕ} (C : Program n) (source flag : Fin n) (h : source ≠ flag) :
    Program n := C ++ [.cx source flag h] ++ C.reverse

@[simp] theorem copyUncompute_length {n : ℕ} (C : Program n)
    (source flag : Fin n) (h : source ≠ flag) :
    (copyUncompute C source flag h).length = 2 * C.length + 1 := by
  simp [copyUncompute]; omega

/-- No workspace hypothesis is needed: every non-flag input bit is restored. -/
theorem copyUncompute_correct {n : ℕ} (C : Program n) (x : Bits n)
    (source flag : Fin n) (hs : source ≠ flag) (h : Avoids C flag) :
    run (copyUncompute C source flag hs) x =
      Function.update x flag (Bool.xor (run C x source) (x flag)) := by
  have hr : Avoids C.reverse flag := by simpa [Avoids] using h
  simp only [copyUncompute, run_append, run_cons, run_nil, Gate.apply]
  rw [run_at_avoided C x flag h, run_update _ _ _ _ hr, run_reverse_cancel]

/-- Repeated controls are compiled to CNOT, never to an illegal placement. -/
def xorAnd {n : ℕ} (a b t : Fin n) (hat : a ≠ t) (hbt : b ≠ t) : Gate n :=
  if hab : a = b then .cx a t hat else .ccx a b t hab hat hbt

@[simp] theorem xorAnd_apply {n : ℕ} (a b t : Fin n)
    (hat : a ≠ t) (hbt : b ≠ t) (x : Bits n) :
    (xorAnd a b t hat hbt).apply x =
      Function.update x t (Bool.xor (x a && x b) (x t)) := by
  unfold xorAnd
  split_ifs with h <;> simp_all [Gate.apply]

@[simp] theorem xorAnd_target {n : ℕ} (a b t : Fin n)
    (hat : a ≠ t) (hbt : b ≠ t) : (xorAnd a b t hat hbt).target = t := by
  unfold xorAnd
  split_ifs <;> rfl

theorem xorAnd_avoids {n : ℕ} (a b t i : Fin n)
    (hat : a ≠ t) (hbt : b ≠ t)
    (ha : a ≠ i) (hb : b ≠ i) (ht : t ≠ i) :
    (xorAnd a b t hat hbt).Avoids i := by
  unfold xorAnd
  split_ifs <;> simp_all [Gate.Avoids]

open PlanarHom.ParsimoniousNorOneInThree in
/-- Eleven actual reversible gates generate all four NOR-target store bits. -/
def norBlock {n : ℕ} (a b : Fin n) (out : Fin 4 ↪ Fin n)
    (ha : ∀ j, a ≠ out j) (hb : ∀ j, b ≠ out j) : Program n :=
  [.flip (out 0), .cx a (out 0) (ha 0), .cx b (out 0) (hb 0),
   xorAnd a b (out 0) (ha 0) (hb 0),
   .flip (out 1), .cx a (out 1) (ha 1), .cx b (out 1) (hb 1),
   .cx b (out 2) (hb 2), xorAnd a b (out 2) (ha 2) (hb 2),
   .cx a (out 3) (ha 3), xorAnd a b (out 3) (ha 3) (hb 3)]

@[simp] theorem norBlock_length {n : ℕ} (a b : Fin n) (out : Fin 4 ↪ Fin n)
    (ha : ∀ j, a ≠ out j) (hb : ∀ j, b ≠ out j) :
    (norBlock a b out ha hb).length = 11 := rfl

theorem norBlock_avoids {n : ℕ} (a b i : Fin n) (out : Fin 4 ↪ Fin n)
    (ha : ∀ j, a ≠ out j) (hb : ∀ j, b ≠ out j)
    (hai : a ≠ i) (hbi : b ≠ i) (hoi : ∀ j, out j ≠ i) :
    Avoids (norBlock a b out ha hb) i := by
  intro g hg
  simp only [norBlock, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact xorAnd_avoids _ _ _ _ _ _ hai hbi (hoi _)
    | simp_all [Gate.Avoids]

/-- All old wires are unchanged, including either control. -/
theorem norBlock_outside {n : ℕ} (a b i : Fin n) (out : Fin 4 ↪ Fin n)
    (ha : ∀ j, a ≠ out j) (hb : ∀ j, b ≠ out j)
    (hi : ∀ j, i ≠ out j) (x : Bits n) :
    run (norBlock a b out ha hb) x i = x i := by
  simp only [norBlock, run_cons, run_nil, xorAnd_apply, Gate.apply_flip, Gate.apply_cx,
    Function.update_apply, hi, ↓reduceIte]

open PlanarHom.ParsimoniousNorOneInThree in
theorem norBlock_output {n : ℕ} (a b : Fin n) (out : Fin 4 ↪ Fin n)
    (ha : ∀ j, a ≠ out j) (hb : ∀ j, b ≠ out j) (x : Bits n) (j : Fin 4) :
    run (norBlock a b out ha hb) x (out j) =
      Bool.xor (extension (x a) (x b) j) (x (out j)) := by
  have ho : ∀ j k : Fin 4, out j = out k ↔ j = k :=
    fun j k => out.injective.eq_iff
  fin_cases j <;>
    simp only [norBlock, run_cons, run_nil, xorAnd_apply, Gate.apply_flip, Gate.apply_cx,
      Function.update_apply, ha, hb, ho]
  all_goals norm_num [extension]
  all_goals cases hxa : (x a) <;> cases hxb : (x b) <;> cases hx0 : (x (out 0)) <;>
    cases hx1 : (x (out 1)) <;> cases hx2 : (x (out 2)) <;> cases hx3 : (x (out 3)) <;> rfl

open PlanarHom.CountingCookLevin

/-- A store is padded with zeros, not with extra guessed witness bits. -/
def Represents {n : ℕ} (x : Bits n) (xs : List Bool) : Prop :=
  ∀ i : Fin n, x i = readBit xs i.val

def freshPorts {n : ℕ} (start : ℕ) (h : start + 4 ≤ n) : Fin 4 ↪ Fin n where
  toFun j := ⟨start + j.val, by omega⟩
  inj' := by intro a b hab; apply Fin.ext; have := congrArg Fin.val hab; simp_all

@[simp] theorem freshPorts_val {n : ℕ} (start : ℕ) (h : start + 4 ≤ n) (j : Fin 4) :
    (freshPorts start h j).val = start + j.val := rfl

def readAddress {n : ℕ} (zero : Fin n) (start : ℕ) (hs : start ≤ n) (addr : ℕ) :
    Fin n := if h : addr < start then ⟨addr, by omega⟩ else zero

theorem readAddress_lt {n : ℕ} (zero : Fin n) (start : ℕ) (hs : start ≤ n)
    (hz : zero.val < start) (addr : ℕ) :
    (readAddress zero start hs addr).val < start := by
  unfold readAddress; split_ifs <;> simp_all

theorem readAddress_value {n : ℕ} (zero : Fin n) (xs : List Bool) (hs : xs.length ≤ n)
    (x : Bits n) (hr : Represents x xs) (hz : x zero = false) (addr : ℕ) :
    x (readAddress zero xs.length hs addr) = readBit xs addr := by
  unfold readAddress
  split_ifs with h
  · exact hr _
  · simp [hz, readBit, List.getElem?_eq_none (Nat.le_of_not_gt h)]

def compileStep {n : ℕ} (zero : Fin n) (start : ℕ)
    (hz : zero.val < start) (h : start + 4 ≤ n) (p : ℕ × ℕ) : Program n :=
  norBlock (readAddress zero start (by omega) p.1)
    (readAddress zero start (by omega) p.2) (freshPorts start h)
    (fun j he => by
      have hk := readAddress_lt zero start (by omega) hz p.1
      have hv := congrArg Fin.val he
      simp only [freshPorts_val] at hv
      omega)
    (fun j he => by
      have hk := readAddress_lt zero start (by omega) hz p.2
      have hv := congrArg Fin.val he
      simp only [freshPorts_val] at hv
      omega)

@[simp] theorem compileStep_length {n : ℕ} (zero : Fin n) (start : ℕ)
    (hz : zero.val < start) (h : start + 4 ≤ n) (p : ℕ × ℕ) :
    (compileStep zero start hz h p).length = 11 := rfl

theorem compileStep_correct {n : ℕ} (zero : Fin n) (xs : List Bool)
    (hz : zero.val < xs.length) (h : xs.length + 4 ≤ n) (p : ℕ × ℕ)
    (x : Bits n) (hr : Represents x xs) (hxz : x zero = false) :
    Represents (run (compileStep zero xs.length hz h p) x) (norStep xs p) := by
  intro i
  by_cases hi : i.val < xs.length
  · rw [compileStep, norBlock_outside]
    · rw [norStep_read_old _ _ _ hi]; exact hr i
    · intro j he
      have hv := congrArg Fin.val he
      simp only [freshPorts_val] at hv
      omega
  · by_cases hin : i.val < xs.length + 4
    · let j : Fin 4 := ⟨i.val - xs.length, by omega⟩
      have hij : freshPorts xs.length h j = i := by
        apply Fin.ext; simp [freshPorts_val, j]; omega
      rw [← hij, compileStep, norBlock_output,
        readAddress_value zero xs (by omega) x hr hxz,
        readAddress_value zero xs (by omega) x hr hxz]
      have hzero : x (freshPorts xs.length h j) = false := by
        rw [hr]
        have hk : xs.length ≤ (freshPorts xs.length h j).val := by simp
        simp only [readBit, List.getElem?_eq_none hk, Option.getD_none]
      rw [hzero, Bool.xor_false]
      simp only [readBit, norStep, freshPorts_val]
      rw [List.getElem?_append_right (Nat.le_add_right xs.length j.val)]
      simp only [Nat.add_sub_cancel_left, List.getElem?_ofFn]
      simp [j.isLt]
    · rw [compileStep, norBlock_outside]
      · rw [hr]
        have hk : (norStep xs p).length ≤ i.val := by simp; omega
        simp only [readBit, List.getElem?_eq_none (Nat.le_of_not_gt hi),
          List.getElem?_eq_none hk, Option.getD_none]
      · intro j he
        have hv := congrArg Fin.val he
        simp only [freshPorts_val] at hv
        have hj := j.isLt
        omega

/-- Every source address is interpreted at the current store length, including
malformed addresses. Forward references read the actual fixed zero wire. -/
def compileNor {n : ℕ} (zero : Fin n) :
    (start : ℕ) → (gs : NorGates) → zero.val < start → start + 4 * gs.length ≤ n → Program n
  | _, [], _, _ => []
  | start, p :: ps, hz, h =>
      compileStep zero start hz (by simp only [List.length_cons] at h; omega) p ++
      compileNor zero (start + 4) ps (by omega) (by simp only [List.length_cons] at h; omega)

@[simp] theorem compileNor_length {n : ℕ} (zero : Fin n) (start : ℕ) (gs : NorGates)
    (hz : zero.val < start) (h : start + 4 * gs.length ≤ n) :
    (compileNor zero start gs hz h).length = 11 * gs.length := by
  induction gs generalizing start with
  | nil => rfl
  | cons p ps ih => simp [compileNor, ih]; omega

theorem compileNor_correct {n : ℕ} (zero : Fin n) (xs : List Bool) (gs : NorGates)
    (hz : zero.val < xs.length) (h : xs.length + 4 * gs.length ≤ n)
    (x : Bits n) (hr : Represents x xs) (hxz : x zero = false) :
    Represents (run (compileNor zero xs.length gs hz h) x) (runNor gs xs) := by
  induction gs generalizing xs x with
  | nil => exact hr
  | cons p ps ih =>
    simp only [compileNor, run_append]
    have hstep := compileStep_correct zero xs hz (by simp only [List.length_cons] at h; omega)
      p x hr hxz
    have hzero : run (compileStep zero xs.length hz
        (by simp only [List.length_cons] at h; omega) p) x zero = false := by
      rw [hstep, norStep_read_old _ _ _ hz, ← hr zero, hxz]
    have hp := ih (norStep xs p) (by simpa using (show zero.val < xs.length + 4 by omega))
      (by rw [norStep_length]; have hl : (p :: ps).length = ps.length + 1 := rfl; omega)
      _ hstep hzero
    simpa [runNor, List.foldl_cons] using hp

theorem compileStep_avoids {n : ℕ} (zero : Fin n) (start : ℕ)
    (hz : zero.val < start) (h : start + 4 ≤ n) (p : ℕ × ℕ)
    (i : Fin n) (hi : start + 4 ≤ i.val) :
    Avoids (compileStep zero start hz h p) i := by
  apply norBlock_avoids
  · intro he; have ht := readAddress_lt zero start (by omega) hz p.1
    have hv := congrArg Fin.val he; omega
  · intro he; have ht := readAddress_lt zero start (by omega) hz p.2
    have hv := congrArg Fin.val he; omega
  · intro j he
    have hv := congrArg Fin.val he
    simp only [freshPorts_val] at hv
    have hj := j.isLt
    omega

theorem compileNor_avoids {n : ℕ} (zero : Fin n) (start : ℕ) (gs : NorGates)
    (hz : zero.val < start) (h : start + 4 * gs.length ≤ n)
    (i : Fin n) (hi : start + 4 * gs.length ≤ i.val) :
    Avoids (compileNor zero start gs hz h) i := by
  induction gs generalizing start with
  | nil => simp [compileNor, Avoids]
  | cons p ps ih =>
    intro g hg
    simp only [compileNor, List.mem_append] at hg
    rcases hg with hg | hg
    · exact compileStep_avoids zero start hz _ p i
        (by simp only [List.length_cons] at hi; omega) g hg
    · exact ih _ _ _ (by simp only [List.length_cons] at hi; omega) g hg

namespace Instance
open Counting.CookLevin

def width (c : Counting.CookLevin.Instance) : ℕ := c.arity + 4 + 4 * c.gates.length + 1

def zeroWire (c : Counting.CookLevin.Instance) : Fin (width c) :=
  ⟨c.arity + 1, by unfold width; omega⟩
def trueWire (c : Counting.CookLevin.Instance) : Fin (width c) :=
  ⟨c.arity, by unfold width; omega⟩
def flagWire (c : Counting.CookLevin.Instance) : Fin (width c) :=
  ⟨c.arity + 4 + 4 * c.gates.length, by unfold width; omega⟩

def sourceWire (c : Counting.CookLevin.Instance) : Fin (width c) :=
  readAddress (zeroWire c) (c.arity + 4 + 4 * c.gates.length)
    (by unfold width; omega) c.output

theorem source_ne_flag (c : Counting.CookLevin.Instance) : sourceWire c ≠ flagWire c := by
  have h := readAddress_lt (zeroWire c) (c.arity + 4 + 4 * c.gates.length)
    (by unfold width; omega) (by simp [zeroWire]; omega) c.output
  intro he
  have hv := congrArg Fin.val he
  simp only [sourceWire, flagWire] at hv
  omega

/-- Source input bits occupy the first arity wires; every other input is zero. -/
def input (c : Counting.CookLevin.Instance) (w : Bits c.arity) : Bits (width c) :=
  fun i => readBit (List.ofFn w) i.val

def compute (c : Counting.CookLevin.Instance) : Program (width c) :=
  .flip (trueWire c) ::
  compileNor (zeroWire c) (c.arity + 4) c.gates (by simp [zeroWire])
    (by unfold width; omega)

def cleanEvaluator (c : Counting.CookLevin.Instance) : Program (width c) :=
  copyUncompute (compute c) (sourceWire c) (flagWire c) (source_ne_flag c)

@[simp] theorem compute_length (c : Counting.CookLevin.Instance) :
    (compute c).length = 11 * c.gates.length + 1 := by
  change (compileNor (zeroWire c) (c.arity + 4) c.gates _ _).length + 1 = _
  exact congrArg (fun k => k + 1) (compileNor_length (zeroWire c) (c.arity + 4) c.gates _ _)

@[simp] theorem cleanEvaluator_length (c : Counting.CookLevin.Instance) :
    (cleanEvaluator c).length = 22 * c.gates.length + 3 := by
  simp [cleanEvaluator]; omega

theorem compute_avoids_flag (c : Counting.CookLevin.Instance) :
    Avoids (compute c) (flagWire c) := by
  intro g hg
  simp only [compute, List.mem_cons] at hg
  rcases hg with rfl | hg
  · simp only [Gate.Avoids]
    intro he; have hv := congrArg Fin.val he
    simp only [trueWire, flagWire] at hv; omega
  · exact compileNor_avoids _ _ _ _ _ _ (by rfl) g hg

theorem initialized (c : Counting.CookLevin.Instance) (w : Bits c.arity) :
    Represents ((Gate.flip (trueWire c)).apply (input c w))
      (Counting.CookLevin.Instance.initial (List.ofFn w)) := by
  intro i
  simp only [Gate.apply_flip, Function.update_apply, input,
    Counting.CookLevin.Instance.initial]
  by_cases hi : i.val < c.arity
  · have hn : i ≠ trueWire c := by
      intro he; have hv := congrArg Fin.val he; simp [trueWire] at hv; omega
    rw [ite_eq_right hn]
    simp only [readBit]
    rw [List.getElem?_append_left (show i.val < (List.ofFn w).length by simpa using hi)]
  · have hn : (List.ofFn w).length ≤ i.val := by simpa using Nat.le_of_not_gt hi
    simp only [readBit, List.getElem?_eq_none hn, Option.getD_none,
      List.getElem?_append_right hn, List.length_ofFn]
    by_cases he : i = trueWire c
    · subst i; simp [trueWire]
    · rw [ite_eq_right he]
      have hne : i.val ≠ c.arity := by
        intro hv; apply he; apply Fin.ext; exact hv
      have hp : 0 < i.val - c.arity := by omega
      have hfalse : [true, false, false, false][i.val - c.arity]?.getD false = false := by
        match hq : i.val - c.arity with
        | 0 => omega
        | 1 => simp
        | 2 => simp
        | 3 => simp
        | k+4 => rw [List.getElem?_eq_none (by simp)]; rfl
      exact hfalse.symm

theorem compute_correct (c : Counting.CookLevin.Instance) (w : Bits c.arity) :
    Represents (run (compute c) (input c w))
      (runNor c.gates (Counting.CookLevin.Instance.initial (List.ofFn w))) := by
  have hr := initialized c w
  have hzero : (Gate.flip (trueWire c)).apply (input c w) (zeroWire c) = false := by
    rw [hr]
    simp only [Counting.CookLevin.Instance.initial, readBit, zeroWire]
    rw [List.getElem?_append_right (by simp)]
    simp
  have ht := compileNor_correct (zeroWire c)
    (Counting.CookLevin.Instance.initial (List.ofFn w)) c.gates
    (by simp [zeroWire, Counting.CookLevin.Instance.initial])
    (by simp [width, Counting.CookLevin.Instance.initial]) _ hr hzero
  simpa [compute, Counting.CookLevin.Instance.initial] using ht

theorem compute_source (c : Counting.CookLevin.Instance) (w : Bits c.arity) :
    run (compute c) (input c w) (sourceWire c) = c.eval (List.ofFn w) := by
  have hr := compute_correct c w
  have hz : run (compute c) (input c w) (zeroWire c) = false := by
    rw [hr, runNor_read_old]
    · simp only [Counting.CookLevin.Instance.initial, readBit, zeroWire]
      rw [List.getElem?_append_right (by simp)]
      simp
    · simp [Counting.CookLevin.Instance.initial, zeroWire]
  have hv := readAddress_value (zeroWire c)
    (runNor c.gates (Counting.CookLevin.Instance.initial (List.ofFn w)))
    (by simp [Counting.CookLevin.Instance.initial, width])
    _ hr hz c.output
  simpa [sourceWire, Counting.CookLevin.Instance.initial,
    Counting.CookLevin.Instance.eval] using hv

/-- Every workspace bit is returned to zero, and the sole output flag equals
the imported Cook–Levin predicate, including malformed addresses. -/
theorem cleanEvaluator_correct (c : Counting.CookLevin.Instance) (w : Bits c.arity) :
    run (cleanEvaluator c) (input c w) =
      Function.update (input c w) (flagWire c) (c.eval (List.ofFn w)) := by
  rw [cleanEvaluator, copyUncompute_correct _ _ _ _ _ (compute_avoids_flag c), compute_source]
  have hz : input c w (flagWire c) = false := by
    simp only [input, readBit, flagWire]
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl
  rw [hz, Bool.xor_false]

end Instance

end AmplitudeNorm.ReversibleBooleanCompiler
