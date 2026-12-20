import AmplitudeNorm.MonomialMachineTransition

/-! Correctness of the executable list evaluator against literal ordered physical
circuit semantics, with precisely one stored library entry per physical gate. -/
noncomputable section
namespace AmplitudeNorm.MonomialMachineSemantics
open MonomialMachineTransition MonomialEvaluation RelationalOracle

variable (G : Library) (hG : ∀ g, IsMonomial (G.matrix g))

theorem next_nonzero {n : ℕ} (p : PlacedGate G n) (x : Bits n) :
    p.matrix (physicalNext G hG p x) x ≠ 0 := by
  apply (placed_matrix_ne_zero_iff p x _).mpr
  refine ⟨?_, ?_⟩
  · intro i hi
    exact fillPorts_off_port p.wires x _ i hi
  · rw [show physicalNext G hG p x ∘ p.wires = nextLocal G hG (physicalRow G p x) from
      fillPorts_comp _ _ _]
    exact nextLocal_nonzero G hG (physicalRow G p x)

theorem next_unique {n : ℕ} (p : PlacedGate G n) (x z : Bits n)
    (hz : p.matrix z x ≠ 0) : z = physicalNext G hG p x :=
  ((placed_isMonomial p (hG p.gate)).1 x).unique hz (next_nonzero G hG p x)

theorem fieldMatrix_next {n : ℕ} (p : PlacedGate G n) (x : Bits n) :
    p.fieldMatrix (physicalNext G hG p x) x =
      G.fieldEntry (entry G hG (physicalRow G p x)) := by
  apply Subtype.ext
  change p.matrix (physicalNext G hG p x) x = _
  have hoff : ∀ i, i ∉ Set.range p.wires → physicalNext G hG p x i = x i :=
    fun i hi => fillPorts_off_port p.wires x _ i hi
  rw [PlacedGate.matrix, ite_eq_left hoff]
  rw [show physicalNext G hG p x ∘ p.wires = nextLocal G hG (physicalRow G p x) from
    fillPorts_comp _ _ _]
  rfl

theorem fieldMatrix_off {n : ℕ} (p : PlacedGate G n) (x z : Bits n)
    (hz : z ≠ physicalNext G hG p x) : p.fieldMatrix z x = 0 := by
  apply Subtype.ext
  change p.matrix z x = 0
  by_contra hn
  exact hz (next_unique G hG p x z hn)

/-- A unique physical path, represented by its endpoint and actual library entry word. -/
def run {n : ℕ} : Circuit G n → Bits n → Bits n × List G.EntryIndex
  | [], x => (x,[])
  | p :: ps, x =>
      let r := run ps (physicalNext G hG p x)
      (r.1,entry G hG (physicalRow G p x) :: r.2)

@[simp] theorem run_word_length {n : ℕ} (C : Circuit G n) (x : Bits n) :
    (run G hG C x).2.length = C.length := by
  induction C generalizing x with
  | nil => rfl
  | cons p ps ih => simp [run,ih]

theorem fold_raw_physical {n : ℕ} (C : Circuit G n) (x : Bits n)
    (w : List G.EntryIndex) :
    (C.map gateRaw).foldl (step G hG) (List.ofFn x,w) =
      (List.ofFn (run G hG C x).1,w ++ (run G hG C x).2) := by
  induction C generalizing x w with
  | nil => simp [run]
  | cons p ps ih =>
    simp only [List.map_cons,List.foldl_cons,step_physical,ih,run,List.append_assoc,
      List.singleton_append]

/-- The matrix sum collapses to the one computed successor at every gate. -/
theorem fieldEval_run {n : ℕ} (C : Circuit G n) (x y : Bits n) :
    C.fieldEval y x =
      if y = (run G hG C x).1 then ((run G hG C x).2.map G.fieldEntry).prod else 0 := by
  classical
  induction C generalizing x with
  | nil => simp [run,Circuit.fieldEval_nil,Matrix.one_apply]
  | cons p ps ih =>
    rw [Circuit.fieldEval_cons,Matrix.mul_apply,
      Finset.sum_eq_single (physicalNext G hG p x)]
    · rw [fieldMatrix_next,ih]
      simp only [run,List.map_cons,List.prod_cons]
      split_ifs <;> simp_all [mul_comm]
    · intro z hz hne
      rw [fieldMatrix_off G hG p x z hne,mul_zero]
    · simp

end AmplitudeNorm.MonomialMachineSemantics
