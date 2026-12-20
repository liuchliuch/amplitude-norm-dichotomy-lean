import AmplitudeNorm.StabilizerRatioMachine

/-! Exact global-phase simulation with a nonzero computational anchor.
The anchor amplitude is retained as a word over a fixed finite algebraic
multiplier alphabet. A fixed-arity gate searches only its local output bits. -/
noncomputable section
namespace AmplitudeNorm.CliffordAnchorSemantics
open CliffordTableau CliffordInitialTableau CliffordTableauRun PauliCentralizer PauliAlgebra
open CliffordStabilizers StabilizerElimination StabilizerAmplitudeRatio StabilizerRatioMachine
open StabilizerTableauProjector CircuitUnitarity

abbrev Pattern (G : Library) := (g : Fin G.gateCount) × (Bits (G.arity g) → Fin 5)
abbrev State (G : Library) (n : ℕ) := List (Label n) × (Bits n × List (Pattern G))

variable (G : Library) (D : DiagonalUnaryFrame)
variable (hD : ∀ g, IsClifford (D.conjugate (G.matrix g)))

def localFactor (r : Pattern G) (b : Bits (G.arity r.1)) : ℂ :=
  ∑ a, D.conjugate (G.matrix r.1) b a * phaseValue (r.2 a).val

def nextBits (r : Pattern G) : Bits (G.arity r.1) :=
  if h : ∃ b, localFactor G D r b ≠ 0 then Classical.choose h else fun _ => false

def multiplier (r : Pattern G) : ℂ := localFactor G D r (nextBits G D r)

def anchorAmplitude {n : ℕ} (s : State G n) : ℂ := (s.2.2.map (multiplier G D)).prod

def phaseMap {n : ℕ} (s : State G n) (p : PlacedGate G n) (a : Bits (G.arity p.gate)) : Fin 5 :=
  ⟨rawRatio (s.1.map encodeLabel,(List.ofFn (fillPorts p.wires s.2.1 a),List.ofFn s.2.1)),
    by have := rawRelative_le_four (StabilizerBasisMachine.rawBuild (s.1.map encodeLabel),
        (List.ofFn (fillPorts p.wires s.2.1 a),List.ofFn s.2.1))
       exact Nat.lt_succ_of_le this⟩

abbrev physicalPattern {n : ℕ} (s : State G n) (p : PlacedGate G n) : Pattern G :=
  ⟨p.gate,phaseMap G s p⟩

def step {n : ℕ} (s : State G n) (p : PlacedGate G n) : State G n :=
  let r := physicalPattern G s p
  (s.1.map (physicalStep G D hD p), fillPorts p.wires s.2.1 (nextBits G D r),s.2.2 ++ [r])

def initial {n : ℕ} (x : Bits n) : State G n := (List.ofFn (basisLabel x),x,[])

def Represents {n : ℕ} (s : State G n) (U : QMatrix n) (x : Bits n) : Prop :=
  (∀ q ∈ s.1, (matrix q).mulVec (fun y => U y x) = (fun y => U y x)) ∧
  (s.1.map (fun q => (1 : QMatrix n) + matrix q)).prod =
    (2 : ℂ)^n • (U * basisProjector x * U.conjTranspose) ∧
  U s.2.1 x = anchorAmplitude G D s ∧ U s.2.1 x ≠ 0

theorem relative_of_represents {n : ℕ} (s : State G n) (U : QMatrix n) (x : Bits n)
    (h : Represents G D s U x) (y : Bits n) :
    U y x = relativePhase (build s.1) y s.2.1 * anchorAmplitude G D s := by
  rw [← h.2.2.1]
  apply relativePhase_correct s.1 (fun y => U y x) ((2 : ℂ)^n) (pow_ne_zero _ (by norm_num)) h.1
  · intro y z
    rw [h.2.1,Matrix.smul_apply,smul_eq_mul,conjugate_basisProjector]
  · exact h.2.2.2

theorem phaseMap_correct {n : ℕ} (s : State G n) (U : QMatrix n) (x : Bits n)
    (h : Represents G D s U x) (p : PlacedGate G n) (a : Bits (G.arity p.gate)) :
    U (fillPorts p.wires s.2.1 a) x =
      phaseValue (phaseMap G s p a).val * anchorAmplitude G D s := by
  rw [show phaseValue (phaseMap G s p a).val =
    relativePhase (build s.1) (fillPorts p.wires s.2.1 a) s.2.1 from rawRatio_physical _ _ _]
  exact relative_of_represents G D s U x h _

theorem fill_twice {m n : ℕ} (p : Fin m ↪ Fin n) (z : Bits n) (a b : Bits m) :
    fillPorts p (fillPorts p z b) a = fillPorts p z a := by
  funext i
  by_cases hi : i ∈ Set.range p
  · obtain ⟨j,rfl⟩ := hi; simp [fillPorts_on_port]
  · rw [fillPorts_off_port _ _ _ i hi,fillPorts_off_port _ _ _ i hi,fillPorts_off_port _ _ _ i hi]

theorem fill_self {m n : ℕ} (p : Fin m ↪ Fin n) (z : Bits n) : fillPorts p z (z ∘ p) = z :=
  fill_recover p z z (fun _ _ => rfl)

theorem lift_mul_entry {m n : ℕ} (p : Fin m ↪ Fin n) (A : QMatrix m) (U : QMatrix n)
    (y x : Bits n) : (liftMatrix p A * U) y x =
      ∑ a, A (y ∘ p) a * U (fillPorts p y a) x := by
  classical
  rw [Matrix.mul_apply,← sum_selected_bits p y (fun a => A (y ∘ p) a * U (fillPorts p y a) x)]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases h : SameOutside p y z
  · simp only [liftMatrix,ite_eq_left h,ite_eq_left (sameOutside_symm h),
      fill_recover p y z (sameOutside_symm h)]
  · have hn : ¬ SameOutside p z y := fun h' => h (sameOutside_symm h')
    simp [liftMatrix,h,hn]

theorem local_output {n : ℕ} (s : State G n) (U : QMatrix n) (x : Bits n)
    (h : Represents G D s U x) (p : PlacedGate G n) (b : Bits (G.arity p.gate)) :
    (liftMatrix p.wires (D.conjugate (G.matrix p.gate)) * U)
      (fillPorts p.wires s.2.1 b) x =
      anchorAmplitude G D s * localFactor G D (physicalPattern G s p) b := by
  rw [lift_mul_entry,fill_comp]
  simp_rw [fill_twice,phaseMap_correct G D s U x h p]
  rw [localFactor,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  change _ = anchorAmplitude G D s * (D.conjugate (G.matrix p.gate) b a * _)
  ring

theorem exists_local_output {n : ℕ} (s : State G n) (U : QMatrix n) (x : Bits n)
    (h : Represents G D s U x) (p : PlacedGate G n) :
    ∃ b, localFactor G D (physicalPattern G s p) b ≠ 0 := by
  classical
  let v : Bits (G.arity p.gate) → ℂ := fun a => phaseValue (phaseMap G s p a).val
  have ha : anchorAmplitude G D s ≠ 0 := h.2.2.1 ▸ h.2.2.2
  have hv : v (s.2.1 ∘ p.wires) ≠ 0 := by
    have he := phaseMap_correct G D s U x h p (s.2.1 ∘ p.wires)
    rw [fill_self,h.2.2.1] at he
    intro hz
    change phaseValue (phaseMap G s p (s.2.1 ∘ p.wires)).val = 0 at hz
    rw [hz,zero_mul] at he
    exact ha he
  by_contra hn
  push_neg at hn
  have hz : (D.conjugate (G.matrix p.gate)).mulVec v = 0 := by
    funext b
    exact hn b
  have hu := CliffordFrameAlgebraic.conjugate_left_unitary D _ (G.left_unitary p.gate)
  have he := congrArg (fun M : QMatrix (G.arity p.gate) => M.mulVec v) hu
  rw [← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero,Matrix.one_mulVec] at he
  exact hv (congrFun he (s.2.1 ∘ p.wires)).symm

theorem multiplier_nonzero {n : ℕ} (s : State G n) (U : QMatrix n) (x : Bits n)
    (h : Represents G D s U x) (p : PlacedGate G n) :
    multiplier G D (physicalPattern G s p) ≠ 0 := by
  have he := exists_local_output G D s U x h p
  dsimp only [multiplier,nextBits]
  rw [dite_eq_left he]
  exact Classical.choose_spec he

theorem conjugated_stabilizer {n : ℕ} (E U P : QMatrix n)
    (hE : E.conjTranspose * E = 1) (x : Bits n)
    (hP : P.mulVec (fun y => U y x) = (fun y => U y x)) :
    (E * P * E.conjTranspose).mulVec (fun y => (E * U) y x) = (fun y => (E * U) y x) := by
  have he : (fun y => (E * U) y x) = E.mulVec (fun y => U y x) := rfl
  rw [he,Matrix.mulVec_mulVec]
  have hm : E * P * E.conjTranspose * E = E * P := by
    simp only [Matrix.mul_assoc,hE,Matrix.mul_one]
  rw [hm,← Matrix.mulVec_mulVec,hP]

theorem step_represents {n : ℕ} (s : State G n) (U : QMatrix n) (x : Bits n)
    (h : Represents G D s U x) (p : PlacedGate G n) :
    Represents G D (step G D hD s p) (liftMatrix p.wires (D.conjugate (G.matrix p.gate)) * U) x := by
  let E := liftMatrix p.wires (D.conjugate (G.matrix p.gate))
  have hEl : E.conjTranspose * E = 1 := by
    rw [← lift_star,← lift_mul,CliffordFrameAlgebraic.conjugate_left_unitary D _ (G.left_unitary _),lift_one]
  have hEr : E * E.conjTranspose = 1 := by
    have hu : D.conjugate (G.matrix p.gate) * (D.conjugate (G.matrix p.gate)).conjTranspose = 1 := by
      rw [← CliffordFrameAlgebraic.conjugate_star,← D.conjugate_mul,G.right_unitary,D.conjugate_one]
    rw [← lift_star,← lift_mul,hu,lift_one]
  constructor
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    rw [physicalStep_correct]
    exact conjugated_stabilizer E U (matrix r) hEl x (h.1 r hr)
  constructor
  · change ((s.1.map (physicalStep G D hD p)).map (fun q => (1 : QMatrix n) + matrix q)).prod = _
    simp only [List.map_map,Function.comp_def,physicalStep_correct]
    have hm (q : Label n) : (1 : QMatrix n) + E * matrix q * E.conjTranspose =
        E * (1 + matrix q) * E.conjTranspose := (conjugate_one_add E hEr _).symm
    change (s.1.map (fun q => 1 + E * matrix q * E.conjTranspose)).prod = _
    simp_rw [hm]
    have hp := conjugate_product E hEl hEr (s.1.map (fun q => (1 : QMatrix n) + matrix q))
    simp only [List.map_map,Function.comp_def] at hp
    rw [hp,h.2.1,Matrix.mul_smul,Matrix.smul_mul]
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rfl
  constructor
  · change (E * U) (fillPorts p.wires s.2.1 (nextBits G D (physicalPattern G s p))) x = _
    rw [local_output G D s U x h p]
    simp [anchorAmplitude,step,multiplier,List.map_append,List.prod_append]
  · change (E * U) (fillPorts p.wires s.2.1 (nextBits G D (physicalPattern G s p))) x ≠ 0
    rw [local_output G D s U x h p]
    exact mul_ne_zero (h.2.2.1 ▸ h.2.2.2) (multiplier_nonzero G D s U x h p)

theorem initial_represents {n : ℕ} (x : Bits n) : Represents G D (initial G x) 1 x := by
  classical
  constructor
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    rw [basisLabel_matrix]
    simpa only [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using
      (column_stabilizers (1 : QMatrix n) (by simp) (isClifford_one n) x
        (fun j => decide (j=i))).2
  constructor
  · simpa only [initial,List.map_ofFn,Function.comp_def,Matrix.conjTranspose_one,Matrix.one_mul,
      Matrix.mul_one] using basis_projector_product x
  · change (1 : QMatrix n) x x = 1 ∧ (1 : QMatrix n) x x ≠ 0
    simp

def run {n : ℕ} (C : Circuit G n) (s : State G n) : State G n := C.foldl (step G D hD) s

theorem run_represents {n : ℕ} (C : Circuit G n) (s : State G n) (U : QMatrix n) (x : Bits n)
    (h : Represents G D s U x) : Represents G D (run G D hD C s) (C.frameEval D * U) x := by
  induction C generalizing s U with
  | nil => simpa [run,Circuit.frameEval] using h
  | cons p ps ih =>
    have hr := ih (step G D hD s p) _ (step_represents G D hD s U x h p)
    simpa only [run,List.foldl_cons,Circuit.frameEval,Matrix.mul_assoc] using hr

theorem final_represents {n : ℕ} (C : Circuit G n) (x : Bits n) :
    Represents G D (run G D hD C (initial G x)) (C.frameEval D) x := by
  simpa using run_represents G D hD C (initial G x) 1 x (initial_represents G D x)

end AmplitudeNorm.CliffordAnchorSemantics
