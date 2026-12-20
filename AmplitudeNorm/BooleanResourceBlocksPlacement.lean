import AmplitudeNorm.BooleanResourceBlocks
import AmplitudeNorm.ResourceNetworkSubstitution

/-! Arbitrary ordered reference-gate placements commute with interleaved
encoding. Untouched physical wires remain literal identity wires. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AmplitudeNorm.BooleanResourceBlocks
open BooleanResources ResourceNetworkMachine CircuitUnitarity
attribute [local instance] Classical.propDecidable

theorem code_eq_doubleBits {n : ℕ} (x : Bits n) : code x = doubleBits x := rfl

def logicalIndex {n : ℕ} (j : Fin (2*n)) : Fin n := ⟨j.val/2,by omega⟩

theorem doublePorts_mod {m n : ℕ} (e : Fin m ↪ Fin n) (j : Fin (2*m)) :
    (doublePorts e j).val%2 = j.val%2 := by
  dsimp [doublePorts]
  omega

theorem doublePorts_div {m n : ℕ} (e : Fin m ↪ Fin n) (j : Fin (2*m)) :
    logicalIndex (doublePorts e j) = e (logicalIndex j) := by
  apply Fin.ext
  dsimp [doublePorts,logicalIndex]
  omega

theorem code_select {m n : ℕ} (e : Fin m ↪ Fin n) (x : Bits n) :
    code x ∘ doublePorts e = code (x ∘ e) := by
  funext j
  change (if (doublePorts e j).val%2=0 then x (logicalIndex (doublePorts e j))
    else !x (logicalIndex (doublePorts e j))) =
      if j.val%2=0 then x (e (logicalIndex j)) else !x (e (logicalIndex j))
  rw [doublePorts_mod,doublePorts_div]

theorem doublePorts_range {m n : ℕ} (e : Fin m ↪ Fin n) (j : Fin (2*n)) :
    j ∈ Set.range (doublePorts e) ↔ logicalIndex j ∈ Set.range e := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨logicalIndex k,(doublePorts_div e k).symm⟩
  · rintro ⟨i,hi⟩
    let k : Fin (2*m) := ⟨2*i.val+j.val%2,by omega⟩
    refine ⟨k,?_⟩
    apply Fin.ext
    have hq : logicalIndex k = i := by apply Fin.ext; dsimp [logicalIndex,k]; omega
    change 2*(e (logicalIndex k)).val+k.val%2=j.val
    rw [hq,hi]
    dsimp [logicalIndex,k]
    omega

theorem code_fill {m n : ℕ} (e : Fin m ↪ Fin n) (x : Bits n) (a : Bits m) :
    fillPorts (doublePorts e) (code x) (code a) = code (fillPorts e x a) := by
  funext j
  by_cases hj : logicalIndex j ∈ Set.range e
  · obtain ⟨i,hi⟩ := hj
    let k : Fin (2*m) := ⟨2*i.val+j.val%2,by omega⟩
    have hq : logicalIndex k = i := by apply Fin.ext; dsimp [logicalIndex,k]; omega
    have he : doublePorts e k = j := by
      apply Fin.ext
      change 2*(e (logicalIndex k)).val+k.val%2=j.val
      rw [hq,hi]
      dsimp [logicalIndex,k]
      omega
    rw [← he,fillPorts_on_port]
    change (if k.val%2=0 then a (logicalIndex k) else !a (logicalIndex k)) =
      if (doublePorts e k).val%2=0 then fillPorts e x a (logicalIndex (doublePorts e k))
      else !fillPorts e x a (logicalIndex (doublePorts e k))
    rw [doublePorts_mod,doublePorts_div,hq,fillPorts_on_port]
  · have hn := (doublePorts_range e j).not.mpr hj
    rw [fillPorts_off_port _ _ _ j hn]
    change (if j.val%2=0 then x (logicalIndex j) else !x (logicalIndex j)) =
      if j.val%2=0 then fillPorts e x a (logicalIndex j) else !fillPorts e x a (logicalIndex j)
    rw [fillPorts_off_port _ _ _ _ hj]

theorem code_sameOutside {m n : ℕ} (e : Fin m ↪ Fin n) (x y : Bits n) :
    SameOutside (doublePorts e) (code y) (code x) ↔ SameOutside e y x := by
  constructor
  · intro h i hi
    have he : logicalIndex (even n i) = i := by apply Fin.ext; simp [logicalIndex,even]
    have hn : even n i ∉ Set.range (doublePorts e) := by
      rw [doublePorts_range,he]; exact hi
    simpa [code,even] using h (even n i) hn
  · intro h j hj
    have hn := (doublePorts_range e j).not.mp hj
    change (if j.val%2=0 then y (logicalIndex j) else !y (logicalIndex j)) =
      if j.val%2=0 then x (logicalIndex j) else !x (logicalIndex j)
    rw [h _ hn]

theorem valid_of_local_and_outside {m n : ℕ} (e : Fin m ↪ Fin n)
    (x : Bits n) (y : Bits (2*n))
    (ho : SameOutside (doublePorts e) y (code x))
    (hl : valid (y ∘ doublePorts e)) : valid y := by
  obtain ⟨a,ha⟩ := (valid_iff_range _).mp hl
  apply (valid_iff_range y).mpr
  refine ⟨fillPorts e x a,?_⟩
  rw [← code_fill,ha]
  exact fill_recover (doublePorts e) (code x) y ho

theorem embedding_mul_apply {m n : ℕ} (M : Matrix (Bits n) (Bits m) ℂ)
    (y : Bits (2*n)) (x : Bits m) :
    (embedding n * M) y x = if valid y then M (decode y) x else 0 := by
  classical
  by_cases hy : valid y
  · have he : y=code (decode y) := hy
    rw [he]
    simp [Matrix.mul_apply,embedding,functionMatrix,code_injective.eq_iff,valid]
  · have hn (b : Bits n) : y ≠ code b := by
      intro he; exact hy ((valid_iff_range y).mpr ⟨b,he.symm⟩)
    simp [Matrix.mul_apply,embedding,functionMatrix,hn,hy]

theorem mul_embedding_apply {k n : ℕ} (M : Matrix (Bits k) (Bits (2*n)) ℂ)
    (y : Bits k) (x : Bits n) : (M * embedding n) y x = M y (code x) := by
  classical
  simp [Matrix.mul_apply,embedding,functionMatrix]

theorem encoded_code_input {m n : ℕ} (M : Matrix (Bits n) (Bits m) ℂ)
    (y : Bits (2*n)) (x : Bits m) :
    encoded M y (code x) = if valid y then M (decode y) x else 0 := by
  classical
  change ((embedding n * M) * (embedding m).conjTranspose) y (code x) = _
  have hc (a : Bits m) : (embedding m).conjTranspose a (code x) =
      if a=x then (1:ℂ) else 0 := by
    simp [Matrix.conjTranspose_apply,embedding,functionMatrix,code_injective.eq_iff,eq_comm]
  rw [Matrix.mul_apply]
  simp only [hc,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact embedding_mul_apply M y x

/-- Full input-space lifting intertwines with the logical embedding, with
arbitrary ordered injective ports and literal untouched physical bypass bits. -/
theorem encoded_placement {m n : ℕ} (e : Fin m ↪ Fin n) (M : QMatrix m) :
    liftMatrix (doublePorts e) (encoded M) * embedding n =
      embedding n * liftMatrix e M := by
  classical
  ext y x
  rw [mul_embedding_apply,embedding_mul_apply]
  by_cases hy : valid y
  · obtain ⟨b,rfl⟩ := (valid_iff_range y).mp hy
    simp [valid,liftMatrix,code_sameOutside,code_select,encoded_code_input]
  · rw [ite_eq_right hy]
    unfold liftMatrix
    by_cases ho : SameOutside (doublePorts e) y (code x)
    · rw [ite_eq_left ho,code_select,encoded_code_input]
      have hl : ¬ valid (y ∘ doublePorts e) := fun h => hy (valid_of_local_and_outside e x y ho h)
      simp [hl]
    · simp [ho]


/-- The literal ideal square block at every ordered reference occurrence. -/
def idealPlaced {H : Library} {n : ℕ} (p : PlacedGate H n) : QMatrix (2*n) :=
  liftMatrix (doublePorts p.wires) (encoded (H.matrix p.gate))

/-- Forward composition of the ideal primitive-derived reference blocks. -/
def idealCircuit {H : Library} {n : ℕ} : Circuit H n → QMatrix (2*n)
  | [] => 1
  | p::ps => idealCircuit ps * idealPlaced p

theorem idealPlaced_embedding {H : Library} {n : ℕ} (p : PlacedGate H n) :
    idealPlaced p * embedding n = embedding n * p.matrix := by
  rw [placed_eq_lift]
  exact encoded_placement p.wires (H.matrix p.gate)

theorem idealCircuit_embedding {H : Library} {n : ℕ} (C : Circuit H n) :
    idealCircuit C * embedding n = embedding n * C.eval := by
  induction C with
  | nil => simp [idealCircuit]
  | cons p ps ih =>
    rw [idealCircuit,Circuit.eval_cons,Matrix.mul_assoc,idealPlaced_embedding,
      ← Matrix.mul_assoc,ih,Matrix.mul_assoc]

/-- Exact target amplitude of every variable-width and variable-length source
circuit, including the empty circuit and arbitrary computational endpoints. -/
theorem idealCircuit_amplitude {H : Library} {n : ℕ} (C : Circuit H n) (x y : Bits n) :
    idealCircuit C (code y) (code x) = C.amplitude x y := by
  have h := congrFun (congrFun (idealCircuit_embedding C) (code y)) x
  rw [mul_embedding_apply,embedding_mul_apply] at h
  simpa [valid,Circuit.amplitude] using h

/-- The block theorem supplies the ideal placement with no further gate identity premise. -/
theorem referenceBlock_placement {n : ℕ} (p : PlacedGate CountingReferenceGates.library n) :
    liftMatrix (doublePorts p.wires) (block p.gate).semantics * embedding n =
      embedding n * p.matrix := by
  rw [block_semantics]
  exact idealPlaced_embedding p

end AmplitudeNorm.BooleanResourceBlocks
