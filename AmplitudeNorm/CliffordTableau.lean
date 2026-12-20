import AmplitudeNorm.CliffordPlacement
import AmplitudeNorm.MonomialMachineTransition

/-! The Pauli-row transition table follows from Clifford normalization.
Verified TM2 list machines implement variable-width scans and writes. -/
noncomputable section
namespace AmplitudeNorm.CliffordTableau
open PauliCentralizer PauliAlgebra CliffordPlacement CircuitUnitarity
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives RelationalOracle
open MonomialMachineLists MonomialMachinePlacement

abbrev Label (n : ℕ) := Bits n × (Bits n × Fin 4)
def matrix {n : ℕ} (l : Label n) : QMatrix n := pauliMatrix l.1 l.2.1 l.2.2

variable (G : Library) (D : DiagonalUnaryFrame)
variable (hD : ∀ g, IsClifford (D.conjugate (G.matrix g)))

abbrev Row := (g : Fin G.gateCount) × Label (G.arity g)
abbrev RawLabel := List Bool × (List Bool × ℕ)

def rawLabelEncoding : BitEncoding RawLabel :=
  BitEncoding.bool.list.prod (BitEncoding.bool.list.prod BitEncoding.nat)

def nextLocal (r : Row G) : Label (G.arity r.1) :=
  let h := (hD r.1).1 (matrix r.2) ⟨r.2.1,r.2.2.1,r.2.2.2,rfl⟩
  (Classical.choose h, Classical.choose (Classical.choose_spec h),
    Classical.choose (Classical.choose_spec (Classical.choose_spec h)))

theorem nextLocal_correct (r : Row G) :
    matrix (nextLocal G D hD r) =
      D.conjugate (G.matrix r.1) * matrix r.2 * (D.conjugate (G.matrix r.1)).conjTranspose := by
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    ((hD r.1).1 (matrix r.2) ⟨r.2.1,r.2.2.1,r.2.2.2,rfl⟩)))).symm

abbrev physicalRow {n : ℕ} (p : PlacedGate G n) (l : Label n) : Row G :=
  ⟨p.gate,(l.1 ∘ p.wires,l.2.1 ∘ p.wires,l.2.2)⟩

def physicalStep {n : ℕ} (p : PlacedGate G n) (l : Label n) : Label n :=
  let q := nextLocal G D hD (physicalRow G p l)
  (fillPorts p.wires l.1 q.1, fillPorts p.wires l.2.1 q.2.1, q.2.2)

theorem outside_extend_fill {m n : ℕ} (p : Fin m ↪ Fin n) (a : Bits n) (b : Bits m) :
    xorBits (outsideBits p a) (extendBits p b) = fillPorts p a b := by
  funext i
  by_cases hi : i ∈ Set.range p
  · obtain ⟨j,rfl⟩ := hi
    simp [xorBits, fillPorts_on_port]
  · simp [xorBits, outside_off p a i hi, extend_off p b i hi, fillPorts_off_port p a b i hi]

/-- Exact physical semantics of one tableau-row update, including its phase. -/
theorem physicalStep_correct {n : ℕ} (p : PlacedGate G n) (l : Label n) :
    matrix (physicalStep G D hD p l) =
      liftMatrix p.wires (D.conjugate (G.matrix p.gate)) * matrix l *
        (liftMatrix p.wires (D.conjugate (G.matrix p.gate))).conjTranspose := by
  let U := D.conjugate (G.matrix p.gate)
  let S := X (outsideBits p.wires l.1) * Z (outsideBits p.wires l.2.1)
  let Q := matrix (nextLocal G D hD (physicalRow G p l))
  have hc : liftMatrix p.wires U * S = S * liftMatrix p.wires U := by
    dsimp [S]
    rw [← Matrix.mul_assoc, ← outside_X_commute, Matrix.mul_assoc,
      ← outside_Z_commute, ← Matrix.mul_assoc]
  have he : liftMatrix p.wires U * matrix l * (liftMatrix p.wires U).conjTranspose =
      S * liftMatrix p.wires Q := by
    rw [show Q = U * matrix (physicalRow G p l).2 * U.conjTranspose from
      nextLocal_correct G D hD (physicalRow G p l)]
    rw [matrix, pauli_split p.wires, ← lift_star, lift_mul, lift_mul]
    change liftMatrix p.wires U * (S * liftMatrix p.wires (matrix (physicalRow G p l).2)) *
      liftMatrix p.wires U.conjTranspose = _
    rw [← Matrix.mul_assoc (liftMatrix p.wires U) S, hc]
    simp only [Matrix.mul_assoc]
  change _ = liftMatrix p.wires U * matrix l * (liftMatrix p.wires U).conjTranspose
  rw [he]
  dsimp only [Q, S, matrix, physicalStep]
  rw [lift_pauli]
  simp only [pauli_eq_XZ]
  rw [Matrix.mul_smul, XZ_mul,
    sign_outside_extend, one_smul, outside_extend_fill, outside_extend_fill]

def encodeLabel {n : ℕ} (l : Label n) : RawLabel :=
  (List.ofFn l.1,List.ofFn l.2.1,l.2.2.val)

def rowTest (r : Row G) (s : RawLabel) (p : RawGate) : Bool :=
  decide (p.1 = r.1.val) && decide (s.2.2 = r.2.2.2.val) &&
    decide (∀ j : Fin (G.arity r.1), lookup s.1 (lookup p.2 j.val 0) false = r.2.1 j) &&
    decide (∀ j : Fin (G.arity r.1), lookup s.2.1 (lookup p.2 j.val 0) false = r.2.2.1 j)

def branch (r : Row G) (s : RawLabel) (p : RawGate) : RawLabel :=
  let q := nextLocal G D hD r
  (patch (pattern q.1) p.2 s.1, patch (pattern q.2.1) p.2 s.2.1,q.2.2.val)

def selectRows : List (Row G) → RawLabel → RawGate → RawLabel
  | [], s, _ => s
  | r::rows, s, p => if rowTest G r s p then branch G D hD r s p
      else selectRows rows s p

def step (s : RawLabel) (p : RawGate) : RawLabel :=
  selectRows G D hD Finset.univ.toList s p

theorem fp_rowTest (r : Row G) :
    FP (rawLabelEncoding.prod rawGateCodec) BitEncoding.bool (fun p => rowTest G r p.1 p.2) := by
  let e := rawLabelEncoding.prod rawGateCodec
  have hs := fp_fst rawLabelEncoding rawGateCodec
  have hp := fp_snd rawLabelEncoding rawGateCodec
  have hx := hs.comp (fp_fst BitEncoding.bool.list (BitEncoding.bool.list.prod BitEncoding.nat))
  have hz := (hs.comp (fp_snd BitEncoding.bool.list (BitEncoding.bool.list.prod BitEncoding.nat))).comp
    (fp_fst BitEncoding.bool.list BitEncoding.nat)
  have hk := (hs.comp (fp_snd BitEncoding.bool.list (BitEncoding.bool.list.prod BitEncoding.nat))).comp
    (fp_snd BitEncoding.bool.list BitEncoding.nat)
  have hg := hp.comp (fp_fst BitEncoding.nat BitEncoding.nat.list)
  have hw := hp.comp (fp_snd BitEncoding.nat BitEncoding.nat.list)
  have ht := (hg.pair (fp_const e BitEncoding.nat r.1.val)).comp NatListSumMachines.fp_equal
  have hphase := (hk.pair (fp_const e BitEncoding.nat r.2.2.2.val)).comp NatListSumMachines.fp_equal
  have hj (j : Fin (G.arity r.1)) :=
    (hw.pair (fp_const e BitEncoding.nat j.val)).comp (fp_lookup BitEncoding.nat 0)
  have hbx (j : Fin (G.arity r.1)) := ((hx.pair (hj j)).comp (fp_lookup BitEncoding.bool false)).comp
    (fp_bool_unary BitEncoding.bool (fun b => decide (b = r.2.1 j)))
  have hbz (j : Fin (G.arity r.1)) := ((hz.pair (hj j)).comp (fp_lookup BitEncoding.bool false)).comp
    (fp_bool_unary BitEncoding.bool (fun b => decide (b = r.2.2.1 j)))
  have hax := FiniteRationalCircuits.fp_all e Finset.univ
    (fun p j => decide (lookup p.1.1 (lookup p.2.2 j.val 0) false = r.2.1 j)) hbx
  have haz := FiniteRationalCircuits.fp_all e Finset.univ
    (fun p j => decide (lookup p.1.2.1 (lookup p.2.2 j.val 0) false = r.2.2.1 j)) hbz
  have h1 := (ht.pair hphase).comp (fp_bool_gate (fun p => p.1 && p.2))
  have h2 := (h1.pair hax).comp (fp_bool_gate (fun p => p.1 && p.2))
  exact ((h2.pair haz).comp (fp_bool_gate (fun p => p.1 && p.2))).congr (fun p => by
    simp only [Function.comp_apply,rowTest,Finset.mem_univ,true_implies,decide_eq_true_eq])

theorem fp_branch (r : Row G) :
    FP (rawLabelEncoding.prod rawGateCodec) rawLabelEncoding (fun p => branch G D hD r p.1 p.2) := by
  have hs := fp_fst rawLabelEncoding rawGateCodec
  have hp := fp_snd rawLabelEncoding rawGateCodec
  have hx := hs.comp (fp_fst BitEncoding.bool.list (BitEncoding.bool.list.prod BitEncoding.nat))
  have hz := (hs.comp (fp_snd BitEncoding.bool.list (BitEncoding.bool.list.prod BitEncoding.nat))).comp
    (fp_fst BitEncoding.bool.list BitEncoding.nat)
  have hw := hp.comp (fp_snd BitEncoding.nat BitEncoding.nat.list)
  have ha := (hw.pair hx).comp (fp_patch (pattern (nextLocal G D hD r).1))
  have hb := (hw.pair hz).comp (fp_patch (pattern (nextLocal G D hD r).2.1))
  exact ha.pair (hb.pair (fp_const _ BitEncoding.nat (nextLocal G D hD r).2.2.val))

theorem fp_selectRows (rows : List (Row G)) :
    FP (rawLabelEncoding.prod rawGateCodec) rawLabelEncoding
      (fun p => selectRows G D hD rows p.1 p.2) := by
  induction rows with
  | nil => exact fp_fst rawLabelEncoding rawGateCodec
  | cons r rows ih =>
    have ht : FP (rawLabelEncoding.prod rawGateCodec) BitEncoding.bool
        (fun p => decide (rowTest G r p.1 p.2 = true)) :=
      (fp_rowTest G r).congr (fun _ => by simp)
    exact ht.ite (fp_branch G D hD r) ih

/-- An actual TM2 polynomial-time update, including all variable-width indexed
reads and writes, not a unit-cost tableau operation. -/
theorem fp_step : FP (rawLabelEncoding.prod rawGateCodec) rawLabelEncoding
    (fun p => step G D hD p.1 p.2) := fp_selectRows G D hD _

theorem rowTest_physical {n : ℕ} (r : Row G) (l : Label n) (p : PlacedGate G n) :
    rowTest G r (encodeLabel l) (gateRaw p) = decide (r = physicalRow G p l) := by
  classical
  rcases r with ⟨g,a,b,k⟩
  rcases p with ⟨g',w⟩
  by_cases hg : g = g'
  · subst g'
    simp only [rowTest,gateRaw,encodeLabel,lookup_ofFn,decide_true,Bool.true_and]
    simp [physicalRow, funext_iff, Function.comp_def, eq_comm, ← Fin.ext_iff, and_assoc, and_left_comm,
      and_comm, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  · have hv : g'.val ≠ g.val := fun h => hg (Fin.ext h.symm)
    have hr : (⟨g,(a,b,k)⟩ : Row G) ≠ physicalRow G ⟨g',w⟩ l :=
      fun h => hg (congrArg Sigma.fst h)
    simp [rowTest,gateRaw,encodeLabel,hv,hr]

theorem selectRows_physical {n : ℕ} (p : PlacedGate G n) (l : Label n)
    (rows : List (Row G)) (hmem : physicalRow G p l ∈ rows) :
    selectRows G D hD rows (encodeLabel l) (gateRaw p) =
      encodeLabel (physicalStep G D hD p l) := by
  induction rows with
  | nil => simp at hmem
  | cons r rows ih =>
    rw [selectRows, rowTest_physical]
    by_cases hr : r = physicalRow G p l
    · subst r
      simp only [decide_true,ite_true,branch,encodeLabel,physicalStep,gateRaw]
      rw [patch_physical,patch_physical]
    · rw [if_neg (by simpa using hr)]
      apply ih
      exact (List.mem_cons.mp hmem).resolve_left (Ne.symm hr)

theorem step_physical {n : ℕ} (p : PlacedGate G n) (l : Label n) :
    step G D hD (encodeLabel l) (gateRaw p) = encodeLabel (physicalStep G D hD p l) :=
  selectRows_physical G D hD p l _ (by simp)

theorem selectRows_sizes (rows : List (Row G)) (s : RawLabel) (p : RawGate) :
    (selectRows G D hD rows s p).1.length = s.1.length ∧
    (selectRows G D hD rows s p).2.1.length = s.2.1.length ∧
    ((selectRows G D hD rows s p).2.2 = s.2.2 ∨ (selectRows G D hD rows s p).2.2 < 4) := by
  induction rows with
  | nil => simp [selectRows]
  | cons r rows ih =>
    simp only [selectRows]
    split_ifs
    · exact ⟨patch_length _ _ _,patch_length _ _ _,Or.inr (nextLocal G D hD r).2.2.isLt⟩
    · exact ih

end AmplitudeNorm.CliffordTableau
