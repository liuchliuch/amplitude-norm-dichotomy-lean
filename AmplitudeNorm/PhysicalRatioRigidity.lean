import AmplitudeNorm.PhysicalDiagonalFilters
import AmplitudeNorm.DaggerLibrary
import AmplitudeNorm.PositiveUnaryWitness
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.ZMultiples

/-! Physical gadget realization of the discrete-ratio rigidity hypotheses.
All backward circuits are literal circuits in the finite dagger-completed library. -/
namespace AmplitudeNorm.PhysicalRatioRigidity
open PhysicalDiagonalFilters FilteredCircuitProbabilities ConditionalDistributionRigidity
open DiscreteRatioRigidity

/-- No backward-circuit hypothesis remains: the auxiliary library realizes it literally. -/
theorem dagger_filtered_ratio_mem {G : Library} (hG : ¬ G.HasForwardCoherence)
    {n : ℕ} (T : Gadget (DaggerLibrary.library G) 1 1) {c : ℂ} (hc : c ≠ 0)
    {r : ℝ} (hr : 0 < r)
    (hT : T.matrix = c • Matrix.diagonal (fun x : Bits 1 => ((if x 0 then r else 1 : ℝ) : ℂ)))
    (C : Circuit (DaggerLibrary.library G) (1+n))
    (ps : List (Fin (1+n) × Bool)) (j : Fin (1+n))
    (p : Fin 1 ↪ Fin (1+n)) (base : Bits (1+n)) (k : ℕ)
    (hE : ∀ x : Bits 1, 0 < (circuitLaw C (fillPorts p base x)).mass (pinEvent ps)) :
    let A := fun x : Bits 1 =>
      (circuitLaw C (fillPorts p base x)).mass ((pinEvent ps).filter (fun y => y j = false)) +
      (circuitLaw C (fillPorts p base x)).mass ((pinEvent ps).filter (fun y => y j = true)) * r ^ k
    ∃ u ∈ positiveRatioGroup (DaggerLibrary.library G),
      (u : ℝ) = A (fun _ => false) / A (fun _ => true) :=
  physical_filtered_ratio_mem (DaggerLibrary.no_coherence hG) T hc hr hT
    C (DaggerLibrary.daggerCircuit C) (DaggerLibrary.daggerCircuit_eval C) ps j p base k hE

/-- Discrete logarithmic closure imposes the conditional Bernoulli restriction on
actual circuit output laws, with filtered ratio membership fully physically derived. -/
theorem actual_conditional_bernoulli_rigidity {G : Library} (hG : ¬ G.HasForwardCoherence)
    {n : ℕ} (T : Gadget (DaggerLibrary.library G) 1 1) {c : ℂ} (hc : c ≠ 0)
    {r : ℝ} (hr : 0 < r) (hrne : r ≠ 1)
    (hT : T.matrix = c • Matrix.diagonal (fun x : Bits 1 => ((if x 0 then r else 1 : ℝ) : ℂ)))
    (C : Circuit (DaggerLibrary.library G) (1+n))
    (ps : List (Fin (1+n) × Bool)) (j : Fin (1+n))
    (p : Fin 1 ↪ Fin (1+n)) (base : Bits (1+n))
    (hE : ∀ x : Bits 1, 0 < (circuitLaw C (fillPorts p base x)).mass (pinEvent ps))
    [DiscreteTopology (logSubgroup (positiveRatioGroup (DaggerLibrary.library G))).topologicalClosure] :
    let μ₀ := circuitLaw C (fillPorts p base (fun _ => false))
    let μ₁ := circuitLaw C (fillPorts p base (fun _ => true))
    let E₀ := (pinEvent ps).filter (fun y => y j = false)
    let E₁ := (pinEvent ps).filter (fun y => y j = true)
    (μ₀.mass E₀ / μ₀.mass (pinEvent ps) = μ₁.mass E₀ / μ₁.mass (pinEvent ps) ∧
      μ₀.mass E₁ / μ₀.mass (pinEvent ps) = μ₁.mass E₁ / μ₁.mass (pinEvent ps)) ∨
    (μ₀.mass E₁ = 0 ∧ μ₁.mass E₀ = 0) ∨ (μ₀.mass E₀ = 0 ∧ μ₁.mass E₁ = 0) := by
  dsimp only
  have h := bernoulli_rigidity_positive_ne_one
    (FiniteLaw.mass_nonneg _ _) (FiniteLaw.mass_nonneg _ _)
    (FiniteLaw.mass_nonneg _ _) (FiniteLaw.mass_nonneg _ _)
    (by rw [event_bit_split _ _ j]; exact hE (fun _ => false))
    (by rw [event_bit_split _ _ j]; exact hE (fun _ => true)) hr hrne
    (logSubgroup (positiveRatioGroup (DaggerLibrary.library G)))
    (fun k => by
      obtain ⟨u, hu, he⟩ := dagger_filtered_ratio_mem hG T hc hr hT C ps j p base k hE
      exact ⟨u, hu, congrArg Real.log he⟩)
  simpa only [event_bit_split] using h

/-- Expose prescribed computational output pins one at a time. -/
def prefixPins {n : ℕ} (pins : ℕ → Fin (1+n) × Bool) : ℕ → List (Fin (1+n) × Bool)
  | 0 => []
  | k+1 => pins k :: prefixPins pins k

theorem pinEvent_prefix_antitone {n : ℕ} (pins : ℕ → Fin (1+n) × Bool) :
    Antitone (fun k => pinEvent (prefixPins pins k)) := by
  apply antitone_nat_of_succ_le
  intro k
  exact Finset.filter_subset _ _

/-- For actual circuit laws, no-coherence plus discrete ratio closure forces equal
success of every common positive computational postselection prefix. No ratio
membership or conditional-law restriction is assumed in this theorem. -/
theorem actual_common_prefix_mass_eq {G : Library} (hG : ¬ G.HasForwardCoherence)
    {n : ℕ} (T : Gadget (DaggerLibrary.library G) 1 1) {c : ℂ} (hc : c ≠ 0)
    {r : ℝ} (hr : 0 < r) (hrne : r ≠ 1)
    (hT : T.matrix = c • Matrix.diagonal (fun x : Bits 1 => ((if x 0 then r else 1 : ℝ) : ℂ)))
    (C : Circuit (DaggerLibrary.library G) (1+n))
    (p : Fin 1 ↪ Fin (1+n)) (base : Bits (1+n))
    (pins : ℕ → Fin (1+n) × Bool) (m : ℕ)
    (hp₀ : 0 < (circuitLaw C (fillPorts p base (fun _ => false))).mass (pinEvent (prefixPins pins m)))
    (hp₁ : 0 < (circuitLaw C (fillPorts p base (fun _ => true))).mass (pinEvent (prefixPins pins m)))
    [DiscreteTopology (logSubgroup (positiveRatioGroup (DaggerLibrary.library G))).topologicalClosure] :
    (circuitLaw C (fillPorts p base (fun _ => false))).mass (pinEvent (prefixPins pins m)) =
      (circuitLaw C (fillPorts p base (fun _ => true))).mass (pinEvent (prefixPins pins m)) := by
  let μ₀ := circuitLaw C (fillPorts p base (fun _ => false))
  let μ₁ := circuitLaw C (fillPorts p base (fun _ => true))
  have hanti := pinEvent_prefix_antitone pins
  apply common_prefix_mass_eq μ₀ μ₁ (fun k => pinEvent (prefixPins pins k)) hanti rfl m hp₀ hp₁
  intro k hk h0 h1
  have hE (x : Bits 1) : 0 < (circuitLaw C (fillPorts p base x)).mass (pinEvent (prefixPins pins k)) := by
    have hx : x = fun _ => x 0 := by funext i; exact congrArg x (Subsingleton.elim i 0)
    cases hb : x 0 <;> simp only [hb] at hx
    · simpa only [hx] using h0
    · simpa only [hx] using h1
  have hnext₀ : 0 < μ₀.mass (pinEvent (prefixPins pins (k + 1))) :=
    lt_of_lt_of_le hp₀ (μ₀.mass_mono (hanti (by omega)))
  have hnext₁ : 0 < μ₁.mass (pinEvent (prefixPins pins (k + 1))) :=
    lt_of_lt_of_le hp₁ (μ₁.mass_mono (hanti (by omega)))
  have h := actual_conditional_bernoulli_rigidity hG T hc hr hrne hT C
    (prefixPins pins k) (pins k).1 p base hE
  change SameOrOpposite _ _
  left
  rcases h with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · cases hb : (pins k).2
    · simpa [prefixPins, pinEvent, hb] using h.1
    · simpa [prefixPins, pinEvent, hb] using h.2
  · cases hb' : (pins k).2
    · have hz : μ₁.mass (pinEvent (prefixPins pins (k + 1))) = 0 := by
        simpa [μ₁, prefixPins, pinEvent, hb'] using hb
      exact (ne_of_gt hnext₁ hz).elim
    · have hz : μ₀.mass (pinEvent (prefixPins pins (k + 1))) = 0 := by
        simpa [μ₀, prefixPins, pinEvent, hb'] using ha
      exact (ne_of_gt hnext₀ hz).elim
  · cases hb' : (pins k).2
    · have hz : μ₀.mass (pinEvent (prefixPins pins (k + 1))) = 0 := by
        simpa [μ₀, prefixPins, pinEvent, hb'] using ha
      exact (ne_of_gt hnext₀ hz).elim
    · have hz : μ₁.mass (pinEvent (prefixPins pins (k + 1))) = 0 := by
        simpa [μ₁, prefixPins, pinEvent, hb'] using hb
      exact (ne_of_gt hnext₁ hz).elim

theorem mem_prefix_event_iff {n : ℕ} (pins : ℕ → Fin (1+n) × Bool) (m : ℕ) (x : Bits (1+n)) :
    x ∈ pinEvent (prefixPins pins m) ↔ ∀ k < m, x (pins k).1 = (pins k).2 := by
  induction m with
  | zero => simp [prefixPins, pinEvent]
  | succ m ih =>
    simp only [prefixPins, pinEvent, Finset.mem_filter, ih]
    constructor
    · rintro ⟨h, hm⟩ k hk
      by_cases hkm : k < m
      · exact h k hkm
      · have he : k = m := by omega
        simpa only [he] using hm
    · intro h
      exact ⟨fun k hk => h k (by omega), h m (by omega)⟩

/-- Number of actually postselected wires outside the unary output port. -/
noncomputable def boundaryPinCount {n : ℕ} (q : Fin 1 ↪ Fin (1+n)) : ℕ := by
  classical
  exact Fintype.card {i : Fin (1+n) // i ∉ Set.range q}

/-- A finite enumeration of the prescribed private output pins, padded harmlessly. -/
noncomputable def boundaryPinSchedule {n : ℕ} (q : Fin 1 ↪ Fin (1+n))
    (base : Bits (1+n)) (k : ℕ) : Fin (1+n) × Bool := by
  classical
  exact if h : k < boundaryPinCount q then
    let i := ((Fintype.equivFin {i : Fin (1+n) // i ∉ Set.range q}).symm ⟨k,h⟩).val
    (i, base i)
  else (q 0, base (q 0))

/-- Every actual unary gadget's complete output boundary event is exactly a prefix
of computational pins; no event-representation hypothesis is necessary. -/
theorem boundary_prefix_event {n : ℕ} (q : Fin 1 ↪ Fin (1+n)) (base x : Bits (1+n)) :
    x ∈ pinEvent (prefixPins (boundaryPinSchedule q base) (boundaryPinCount q)) ↔
      CircuitUnitarity.SameOutside q x base := by
  classical
  rw [mem_prefix_event_iff]
  constructor
  · intro h i hi
    let z : {i : Fin (1+n) // i ∉ Set.range q} := ⟨i,hi⟩
    let k := Fintype.equivFin {i : Fin (1+n) // i ∉ Set.range q} z
    have hk : k.val < boundaryPinCount q := k.isLt
    have he := h k.val hk
    have hketa : (⟨k.val,hk⟩ : Fin (Fintype.card {i : Fin (1+n) // i ∉ Set.range q})) = k := Fin.ext rfl
    simp only [boundaryPinSchedule, dite_eq_left hk] at he
    rw [hketa] at he
    simpa only [k, Equiv.symm_apply_apply, z] using he
  · intro h k hk
    let z := (Fintype.equivFin {i : Fin (1+n) // i ∉ Set.range q}).symm ⟨k,hk⟩
    have he := h z.val z.property
    simpa only [boundaryPinSchedule, dite_eq_left hk] using he

/-- Every actual unary's complete postselection success agrees on both inputs under
the discrete hypothesis. The output-boundary event is now fully enumerated internally. -/
theorem actual_unary_success_eq {G : Library} (hG : ¬ G.HasForwardCoherence)
    (T : Gadget (DaggerLibrary.library G) 1 1) {c : ℂ} (hc : c ≠ 0)
    {r : ℝ} (hr : 0 < r) (hrne : r ≠ 1)
    (hT : T.matrix = c • Matrix.diagonal (fun x : Bits 1 => ((if x 0 then r else 1 : ℝ) : ℂ)))
    (D : Gadget (DaggerLibrary.library G) 1 1)
    (hp₀ : 0 < (circuitLaw D.circuit (fillPorts D.inputPorts D.initialBits (fun _ => false))).mass (outputEvent D))
    (hp₁ : 0 < (circuitLaw D.circuit (fillPorts D.inputPorts D.initialBits (fun _ => true))).mass (outputEvent D))
    [DiscreteTopology (logSubgroup (positiveRatioGroup (DaggerLibrary.library G))).topologicalClosure] :
    (circuitLaw D.circuit (fillPorts D.inputPorts D.initialBits (fun _ => false))).mass (outputEvent D) =
      (circuitLaw D.circuit (fillPorts D.inputPorts D.initialBits (fun _ => true))).mass (outputEvent D) := by
  classical
  rcases D with ⟨w,C,p,q,base,final⟩
  have hw : 1 ≤ w := by have h := (p 0).isLt; omega
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hw
  have he : outputEvent (⟨1+n,C,p,q,base,final⟩ : Gadget (DaggerLibrary.library G) 1 1) =
      pinEvent (prefixPins (boundaryPinSchedule q final) (boundaryPinCount q)) := by
    ext x
    simp only [outputEvent, Finset.mem_filter, Finset.mem_univ, true_and, boundary_prefix_event]
  change (circuitLaw C (fillPorts p base (fun _ => false))).mass _ =
    (circuitLaw C (fillPorts p base (fun _ => true))).mass _
  rw [he]
  apply actual_common_prefix_mass_eq hG T hc hr hrne hT C p base
    (boundaryPinSchedule q final) (boundaryPinCount q)
  · simpa only [he] using hp₀
  · simpa only [he] using hp₁

/-- From the original actual nonscalar witness and no coherence, discreteness of
the generated physical log-ratio group is impossible. No conditional probability,
ratio-realization, event-enumeration, or high-bit orientation hypothesis remains. -/
theorem not_discrete_log_ratios {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hfilter : G.HasUnaryFilter) :
    ¬ DiscreteTopology (logSubgroup (positiveRatioGroup (DaggerLibrary.library G))).topologicalClosure := by
  intro hdisc
  letI := hdisc
  obtain ⟨P,a,b,ha,hb,hab,hP⟩ := PositiveUnaryWitness.exists_positive_diagonal hG hfilter
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hca : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have hr : 0 < b / a := div_pos hb ha
  have hrne : b / a ≠ 1 := by
    intro h
    apply hab
    have he : b = a := (div_eq_one_iff_eq ha0).mp h
    exact he.symm
  have hP' : P.matrix = (a : ℂ) • Matrix.diagonal
      (fun x : Bits 1 => ((if x 0 then b / a else 1 : ℝ) : ℂ)) := by
    rw [hP, ← Matrix.diagonal_smul]
    congr 1
    ext x
    cases hx : x 0 <;> simp [hx, smul_eq_mul, hca, mul_div_cancel₀]
  have he₀ : (circuitLaw P.circuit (fillPorts P.inputPorts P.initialBits (fun _ => false))).mass
      (outputEvent P) = a ^ 2 := by
    simpa [Complex.normSq_apply, pow_two] using
      diagonal_unary_success P _ hP (fun _ => false)
  have he₁ : (circuitLaw P.circuit (fillPorts P.inputPorts P.initialBits (fun _ => true))).mass
      (outputEvent P) = b ^ 2 := by
    simpa [Complex.normSq_apply, pow_two] using
      diagonal_unary_success P _ hP (fun _ => true)
  have hp₀ : 0 < (circuitLaw P.circuit (fillPorts P.inputPorts P.initialBits (fun _ => false))).mass
      (outputEvent P) := by rw [he₀]; positivity
  have hp₁ : 0 < (circuitLaw P.circuit (fillPorts P.inputPorts P.initialBits (fun _ => true))).mass
      (outputEvent P) := by rw [he₁]; positivity
  have he := actual_unary_success_eq hG P hca hr hrne hP' P hp₀ hp₁
  rw [he₀, he₁] at he
  apply hab
  nlinarith

/-- The closed logarithmic subgroup is all of ℝ, by the actual circuit rigidity
and the Archimedean dense-or-cyclic subgroup dichotomy. -/
theorem log_ratio_closure_eq_top {G : Library} (hG : ¬ G.HasForwardCoherence)
    (hfilter : G.HasUnaryFilter) :
    (logSubgroup (positiveRatioGroup (DaggerLibrary.library G))).topologicalClosure = ⊤ := by
  let D := (logSubgroup (positiveRatioGroup (DaggerLibrary.library G))).topologicalClosure
  rcases D.dense_or_cyclic with hd | ⟨a, ha⟩
  · have hc : IsClosed (D : Set ℝ) := isClosed_closure
    apply SetLike.coe_injective
    exact hc.closure_eq.symm.trans hd.closure_eq
  · exfalso
    apply not_discrete_log_ratios hG hfilter
    change DiscreteTopology D
    rw [ha, ← AddSubgroup.zmultiples_eq_closure]
    infer_instance

end AmplitudeNorm.PhysicalRatioRigidity
