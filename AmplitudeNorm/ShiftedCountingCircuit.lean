import AmplitudeNorm.ShiftedCountingPredicate
import AmplitudeNorm.CountingSandwich
import AmplitudeNorm.CountingPhaseGate

/-! Literal reference-library circuits for shifted counting. -/
noncomputable section
namespace AmplitudeNorm.ShiftedCountingCircuit
open Counting.CookLevin CountingReferenceGates CircuitUnitarity
open ReversibleBooleanCompiler

namespace Boundary

def ports (d : Counting.CookLevin.Instance) :
    Fin d.arity ↪ Fin (ReversibleBooleanCompiler.Instance.width d) :=
  Fin.castLEEmb (by unfold ReversibleBooleanCompiler.Instance.width; omega)

def initial (d : Counting.CookLevin.Instance) : Bits (ReversibleBooleanCompiler.Instance.width d) :=
  fun _ => false

def final (d : Counting.CookLevin.Instance) : Bits (ReversibleBooleanCompiler.Instance.width d) :=
  Function.update (initial d) (ReversibleBooleanCompiler.Instance.flagWire d) true

def output (d : Counting.CookLevin.Instance) (z : Bits d.arity) :
    Bits (ReversibleBooleanCompiler.Instance.width d) :=
  Function.update (ReversibleBooleanCompiler.Instance.input d z)
    (ReversibleBooleanCompiler.Instance.flagWire d) (d.eval (List.ofFn z))

@[simp] theorem ports_val (d : Counting.CookLevin.Instance) (i : Fin d.arity) :
    (ports d i).val = i.val := rfl

theorem mem_range_ports (d : Counting.CookLevin.Instance)
    (i : Fin (ReversibleBooleanCompiler.Instance.width d)) :
    i ∈ Set.range (ports d) ↔ i.val < d.arity := by
  constructor
  · rintro ⟨j,rfl⟩; exact j.isLt
  · intro h; exact ⟨⟨i.val,h⟩, Fin.ext rfl⟩

theorem port_ne_flag (d : Counting.CookLevin.Instance) (i : Fin d.arity) :
    ports d i ≠ ReversibleBooleanCompiler.Instance.flagWire d := by
  intro he
  have hv := congrArg Fin.val he
  simp only [ports_val, ReversibleBooleanCompiler.Instance.flagWire] at hv
  have hi := i.isLt
  omega

@[simp] theorem input_on_port (d : Counting.CookLevin.Instance) (z : Bits d.arity)
    (i : Fin d.arity) : ReversibleBooleanCompiler.Instance.input d z (ports d i) = z i := by
  simp [ReversibleBooleanCompiler.Instance.input, PlanarHom.CountingCookLevin.readBit, ports_val]

theorem input_outside (d : Counting.CookLevin.Instance) (z : Bits d.arity)
    (i : Fin (ReversibleBooleanCompiler.Instance.width d)) (hi : i ∉ Set.range (ports d)) :
    ReversibleBooleanCompiler.Instance.input d z i = false := by
  have hb : d.arity ≤ i.val := Nat.le_of_not_gt (fun h => hi ((mem_range_ports d i).mpr h))
  simp only [ReversibleBooleanCompiler.Instance.input, PlanarHom.CountingCookLevin.readBit]
  rw [List.getElem?_eq_none (by simpa using hb)]
  rfl

theorem fill_input (d : Counting.CookLevin.Instance) (z : Bits d.arity) :
    fillPorts (ports d) (initial d) z = ReversibleBooleanCompiler.Instance.input d z := by
  have hc : ReversibleBooleanCompiler.Instance.input d z ∘ ports d = z := by
    funext i; exact input_on_port d z i
  conv_lhs => rw [← hc]
  apply fill_recover
  intro i hi
  exact input_outside d z i hi

@[simp] theorem initial_ports (d : Counting.CookLevin.Instance) :
    initial d ∘ ports d = (fun _ => false) := rfl

@[simp] theorem final_ports (d : Counting.CookLevin.Instance) :
    final d ∘ ports d = (fun _ => false) := by
  funext i
  simp [final, initial, port_ne_flag]

@[simp] theorem output_on_port (d : Counting.CookLevin.Instance) (z : Bits d.arity)
    (i : Fin d.arity) : output d z (ports d i) = z i := by
  simp [output, port_ne_flag]

theorem outside_iff (d : Counting.CookLevin.Instance) (z : Bits d.arity) :
    SameOutside (ports d) (final d) (output d z) ↔ d.eval (List.ofFn z) = true := by
  have hflag : ReversibleBooleanCompiler.Instance.flagWire d ∉ Set.range (ports d) := by
    rw [mem_range_ports]
    simp only [ReversibleBooleanCompiler.Instance.flagWire]
    omega
  constructor
  · intro h
    have he := h _ hflag
    simpa [final, output] using he.symm
  · intro he i hi
    by_cases hf : i = ReversibleBooleanCompiler.Instance.flagWire d
    · subst i; simp [final, output, he]
    · simp [final, output, initial, hf, input_outside d z i hi]

end Boundary

/-- The signed branch sum is the original count plus or minus the requested
threshold, with a concrete binary comparator rather than a counting assumption. -/
theorem predicate_sum (c : Counting.CookLevin.Instance) (k : ℕ) (hk : k ≤ 2^c.arity)
    (phase : Bool) :
    (∑ z : Bits (c.arity+1),
      if (ShiftedCountingPredicate.shifted c k).eval (List.ofFn z) then
        (if phase && z (Fin.last c.arity) then (-1 : ℂ) else 1) else 0) =
      (c.count : ℂ) + (if phase then -(k : ℂ) else k) := by
  classical
  have hc : (∑ w : Bits c.arity, if c.eval (List.ofFn w) then (1 : ℂ) else 0) = c.count := by
    simp [Counting.CookLevin.Instance.count, Counting.Foundation.witnessCount,
      Counting.Foundation.countAccepted]
  have hk' : Counting.Foundation.countAccepted
      (fun w : Bits c.arity => decide (CountingComparator.value w < k)) = k := by
    rw [Counting.Foundation.countAccepted_eq_card]
    simpa using CountingComparator.threshold_count c.arity k hk
  have hl : (∑ w : Bits c.arity, if CountingComparator.value w < k then (1 : ℂ) else 0) = k := by
    have he := congrArg (fun n : ℕ => (n : ℂ)) hk'
    simpa [Counting.Foundation.countAccepted] using he
  let e := Fin.snocEquiv (fun _ : Fin (c.arity+1) => Bool)
  have he (u : Bool) (w : Bits c.arity) : List.ofFn (e (u,w)) = List.ofFn w ++ [u] := by
    change List.ofFn (Fin.snoc w u) = _
    rw [List.ofFn_succ']
    simp
  have hs (u : Bool) (w : Bits c.arity) : e (u,w) (Fin.last c.arity) = u := by
    simp [e, Fin.snocEquiv]
  rw [← e.sum_comp]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [he, hs, ShiftedCountingPredicate.instance_eval, Bool.not_true, Bool.not_false,
    Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false, Bool.and_true, Bool.and_false, decide_eq_true_eq]
  cases phase
  · norm_num only [Bool.false_eq_true, ite_false]
    rw [hc, hl]
    ring
  · have hn : (∑ w : Bits c.arity, if CountingComparator.value w < k then (-1 : ℂ) else 0) = -(k : ℂ) := by
      calc
        _ = -(∑ w : Bits c.arity, if CountingComparator.value w < k then (1 : ℂ) else 0) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro w _
          split_ifs <;> simp
        _ = _ := by rw [hl]
    norm_num only [ite_true, Bool.false_eq_true, ite_false]
    rw [hc, hn]
    ring

/-- The optional phase is a literal Z after the clean reversible evaluator. -/
def middle (d : Counting.CookLevin.Instance) (selector : Fin d.arity) (phase : Bool) :
    Circuit library (ReversibleBooleanCompiler.Instance.width d) :=
  ReversibleBooleanCompiler.Instance.circuit d ++
    CountingPhaseGate.optionalPhase (Boundary.ports d selector) phase

theorem middle_basis (d : Counting.CookLevin.Instance) (selector : Fin d.arity)
    (phase : Bool) (z : Bits d.arity) (r : Bits (ReversibleBooleanCompiler.Instance.width d)) :
    (middle d selector phase).eval r (fillPorts (Boundary.ports d) (Boundary.initial d) z) =
      if r = Boundary.output d z then
        (if phase && z selector then (-1 : ℂ) else 1) else 0 := by
  classical
  rw [middle, Circuit.eval_append, CountingPhaseGate.optionalPhase_eval, Matrix.diagonal_mul,
    Boundary.fill_input, ReversibleBooleanCompiler.Instance.circuit_basis]
  change (if phase && r (Boundary.ports d selector) then (-1 : ℂ) else 1) *
    (if r = Boundary.output d z then 1 else 0) = _
  by_cases h : r = Boundary.output d z
  · subst r; simp
  · simp [h]

/-- The complete emitted circuit: input Hadamards, compute/copy/uncompute,
optional selector Z, and output Hadamards. -/
def reference (c : Counting.CookLevin.Instance) (threshold : ℕ) (phase : Bool) :
    Circuit library (ReversibleBooleanCompiler.Instance.width
      (ShiftedCountingPredicate.shifted c threshold)) :=
  CountingSandwich.sandwich (Boundary.ports (ShiftedCountingPredicate.shifted c threshold))
    (middle (ShiftedCountingPredicate.shifted c threshold) (Fin.last c.arity) phase)

theorem reference_amplitude (c : Counting.CookLevin.Instance) (threshold : ℕ)
    (ht : threshold ≤ 2^c.arity) (phase : Bool) :
    (reference c threshold phase).amplitude
      (Boundary.initial (ShiftedCountingPredicate.shifted c threshold))
      (Boundary.final (ShiftedCountingPredicate.shifted c threshold)) =
      (1/2 : ℂ)^(c.arity+1) *
        ((c.count : ℂ) + (if phase then -(threshold : ℂ) else threshold)) := by
  classical
  rw [reference, CountingSandwich.sandwich_amplitude _ _ _ _
    (Boundary.initial_ports _) (Boundary.final_ports _)
    (Boundary.output (ShiftedCountingPredicate.shifted c threshold))
    (fun z : Bits (c.arity+1) => if phase && z (Fin.last c.arity) then (-1 : ℂ) else 1)
    (middle_basis (ShiftedCountingPredicate.shifted c threshold) (Fin.last c.arity) phase)]
  simp_rw [Boundary.outside_iff]
  exact congrArg (fun v : ℂ => (1/2 : ℂ)^(c.arity+1) * v) (predicate_sum c threshold ht phase)

@[simp] theorem reference_length (c : Counting.CookLevin.Instance) (threshold : ℕ) (phase : Bool) :
    (reference c threshold phase).length =
      22 * (ShiftedCountingPredicate.shifted c threshold).gates.length + 3 +
        (if phase then 1 else 0) + 2 * (c.arity+1) := by
  rw [reference, CountingSandwich.sandwich_length]
  simp [middle, ReversibleBooleanCompiler.Instance.circuit_length,
    CountingPhaseGate.optionalPhase_length]

theorem reference_length_bound (c : Counting.CookLevin.Instance) (threshold : ℕ) (phase : Bool) :
    (reference c threshold phase).length ≤ 22*c.gates.length + 112*c.arity + 314 := by
  rw [reference_length]
  have hb := ShiftedCountingPredicate.instance_gate_bound c threshold
  cases phase <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem reference_width_bound (c : Counting.CookLevin.Instance) (threshold : ℕ) :
    ReversibleBooleanCompiler.Instance.width (ShiftedCountingPredicate.shifted c threshold) ≤
      4*c.gates.length + 21*c.arity + 62 := by
  have hb := ShiftedCountingPredicate.instance_gate_bound c threshold
  unfold ReversibleBooleanCompiler.Instance.width
  rw [ShiftedCountingPredicate.instance_arity]
  omega

/-- Signed shifts use the comparator threshold |k| and phase only when k>0. -/
def circuit (c : Counting.CookLevin.Instance) (k : ℤ) :
    Circuit library (ReversibleBooleanCompiler.Instance.width
      (ShiftedCountingPredicate.shifted c k.natAbs)) :=
  reference c k.natAbs (decide (0 < k))

def initial (c : Counting.CookLevin.Instance) (k : ℤ) :
    Bits (ReversibleBooleanCompiler.Instance.width (ShiftedCountingPredicate.shifted c k.natAbs)) :=
  Boundary.initial (ShiftedCountingPredicate.shifted c k.natAbs)

def final (c : Counting.CookLevin.Instance) (k : ℤ) :
    Bits (ReversibleBooleanCompiler.Instance.width (ShiftedCountingPredicate.shifted c k.natAbs)) :=
  Boundary.final (ShiftedCountingPredicate.shifted c k.natAbs)

/-- The paper's shifted-count amplitude for every allowed integer shift,
including both endpoints and zero. All input and output bits are specified. -/
theorem shifted_amplitude (c : Counting.CookLevin.Instance) (k : ℤ)
    (hl : -((2 : ℤ)^c.arity) ≤ k) (hu : k ≤ (2 : ℤ)^c.arity) :
    (circuit c k).amplitude (initial c k) (final c k) =
      ((c.count : ℂ) - (k : ℂ)) / (2 : ℂ)^(c.arity+1) := by
  have habs : k.natAbs ≤ 2^c.arity := by
    have he : (k.natAbs : ℤ) ≤ (2 : ℤ)^c.arity := by
      rw [Int.natCast_natAbs]
      exact abs_le.mpr ⟨hl,hu⟩
    exact_mod_cast he
  rw [circuit, initial, final, reference_amplitude c k.natAbs habs]
  have hs : (if decide (0 < k) then -(k.natAbs : ℂ) else k.natAbs) = -(k : ℂ) := by
    by_cases h : 0 < k
    · simp only [h, decide_true, ↓reduceIte]
      have he : (k.natAbs : ℂ) = (k : ℂ) := by
        have hh := congrArg (fun t : ℤ => (t : ℂ)) (Int.natAbs_of_nonneg (le_of_lt h))
        simpa only [Int.cast_natCast] using hh
      rw [he]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have he : (k.natAbs : ℤ) = -k := by
        rw [Int.natCast_natAbs, abs_of_nonpos (le_of_not_gt h)]
      have hh := congrArg (fun t : ℤ => (t : ℂ)) he
      simpa only [Int.cast_natCast, Int.cast_neg] using hh
  rw [hs, show (1/2 : ℂ) = (2 : ℂ)⁻¹ by norm_num, inv_pow]
  ring

/-- Polynomial physical resources, independently of the still separate
finite-machine runtime proof for writing the circuit's encoded description. -/
theorem shifted_resources (c : Counting.CookLevin.Instance) (k : ℤ) :
    (circuit c k).length ≤ 22*c.gates.length + 112*c.arity + 314 ∧
      ReversibleBooleanCompiler.Instance.width (ShiftedCountingPredicate.shifted c k.natAbs) ≤
        4*c.gates.length + 21*c.arity + 62 :=
  ⟨reference_length_bound c k.natAbs (decide (0 < k)), reference_width_bound c k.natAbs⟩

end AmplitudeNorm.ShiftedCountingCircuit
