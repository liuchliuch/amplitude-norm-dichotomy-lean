import AmplitudeNorm.StabilizerTableauProjector
import AmplitudeNorm.StabilizerPivotSearch

/-! Phase-aware binary elimination with a retained Pauli witness. Its X-label
map is XOR-linear and annihilates every input row after basis construction. -/
noncomputable section
namespace AmplitudeNorm.StabilizerElimination
open CliffordTableau PauliCentralizer PauliAlgebra StabilizerRowOperations
variable {n : ℕ}
abbrev Basis (n : ℕ) := List (Fin n × Label n)

def zeroBits : Bits n := fun _ => false
def identityLabel : Label n := (zeroBits,zeroBits,0)

@[simp] theorem identity_matrix : matrix (identityLabel (n := n)) = 1 := by
  change pauliMatrix (fun _ => false) (fun _ => false) 0 = 1
  rw [pauli_eq_XZ]
  simp

@[simp] theorem xor_self (a : Bits n) : xorBits a a = zeroBits := by
  funext i; cases h : a i <;> simp [xorBits,zeroBits,h]

@[simp] theorem xor_zero_left (a : Bits n) : xorBits zeroBits a = a := by
  funext i; cases h : a i <;> simp [xorBits,zeroBits,h]

@[simp] theorem xor_zero_right (a : Bits n) : xorBits a zeroBits = a := xorBits_zero a

def bitStep (a : Bits n) (p : Fin n × Label n) : Bits n :=
  if a p.1 then xorBits a p.2.1 else a

def reduceBits (bs : Basis n) (a : Bits n) : Bits n := bs.foldl bitStep a

def stateStep (s : Label n × Label n) (p : Fin n × Label n) : Label n × Label n :=
  if s.1.1 p.1 then (multiply s.1 p.2,multiply s.2 p.2) else s

def reduceState (bs : Basis n) (s : Label n × Label n) : Label n × Label n := bs.foldl stateStep s

def reduce (bs : Basis n) (q : Label n) : Label n := (reduceState bs (q,identityLabel)).1

def witness (bs : Basis n) (q : Label n) : Label n := (reduceState bs (q,identityLabel)).2

theorem stateStep_bits (s : Label n × Label n) (p : Fin n × Label n) :
    (stateStep s p).1.1 = bitStep s.1.1 p := by
  simp only [stateStep,bitStep]
  split_ifs <;> rfl

theorem reduceState_bits (bs : Basis n) (s : Label n × Label n) :
    (reduceState bs s).1.1 = reduceBits bs s.1.1 := by
  induction bs generalizing s with
  | nil => rfl
  | cons p bs ih =>
    change (reduceState bs (stateStep s p)).1.1 = _
    rw [ih,stateStep_bits]
    rfl

theorem reduce_bits (bs : Basis n) (q : Label n) : (reduce bs q).1 = reduceBits bs q.1 :=
  reduceState_bits bs (q,identityLabel)

theorem stateStep_translation (q : Label n) (s : Label n × Label n)
    (hs : s.1.1 = xorBits q.1 s.2.1) (p : Fin n × Label n) :
    (stateStep s p).1.1 = xorBits q.1 (stateStep s p).2.1 := by
  simp only [stateStep]
  split_ifs
  · change xorBits s.1.1 p.2.1 = xorBits q.1 (xorBits s.2.1 p.2.1)
    rw [hs,xorBits_assoc]
  · exact hs

theorem reduceState_translation (bs : Basis n) (q : Label n) (s : Label n × Label n)
    (hs : s.1.1 = xorBits q.1 s.2.1) :
    (reduceState bs s).1.1 = xorBits q.1 (reduceState bs s).2.1 := by
  induction bs generalizing s with
  | nil => exact hs
  | cons p bs ih => exact ih (stateStep s p) (stateStep_translation q s hs p)

theorem reduce_translation (bs : Basis n) (q : Label n) :
    (reduce bs q).1 = xorBits q.1 (witness bs q).1 :=
  reduceState_translation bs q (q,identityLabel) (by simp [identityLabel])

theorem witness_translation (bs : Basis n) (q : Label n)
    (h : reduceBits bs q.1 = zeroBits) : (witness bs q).1 = q.1 := by
  have he := reduce_translation bs q
  rw [reduce_bits,h] at he
  funext i
  have hi := congrFun he i
  cases ha : q.1 i <;> cases hb : (witness bs q).1 i <;> simp_all [xorBits,zeroBits]

theorem stateStep_matrix (q : Label n) (s : Label n × Label n)
    (hs : matrix s.1 = matrix q * matrix s.2) (p : Fin n × Label n) :
    matrix (stateStep s p).1 = matrix q * matrix (stateStep s p).2 := by
  simp only [stateStep]
  split_ifs
  · rw [multiply_matrix,multiply_matrix,hs,Matrix.mul_assoc]
  · exact hs

theorem reduceState_matrix (bs : Basis n) (q : Label n) (s : Label n × Label n)
    (hs : matrix s.1 = matrix q * matrix s.2) :
    matrix (reduceState bs s).1 = matrix q * matrix (reduceState bs s).2 := by
  induction bs generalizing s with
  | nil => exact hs
  | cons p bs ih => exact ih (stateStep s p) (stateStep_matrix q s hs p)

theorem reduce_matrix (bs : Basis n) (q : Label n) :
    matrix (reduce bs q) = matrix q * matrix (witness bs q) :=
  reduceState_matrix bs q (q,identityLabel) (by simp)

theorem stateStep_stabilizes (v : Bits n → ℂ) (s : Label n × Label n)
    (hs : (matrix s.2).mulVec v = v) (p : Fin n × Label n)
    (hp : (matrix p.2).mulVec v = v) : (matrix (stateStep s p).2).mulVec v = v := by
  simp only [stateStep]
  split_ifs
  · exact multiply_stabilizes _ _ v hs hp
  · exact hs

theorem reduceState_stabilizes (bs : Basis n) (v : Bits n → ℂ)
    (hb : ∀ p ∈ bs, (matrix p.2).mulVec v = v) (s : Label n × Label n)
    (hs : (matrix s.2).mulVec v = v) : (matrix (reduceState bs s).2).mulVec v = v := by
  induction bs generalizing s with
  | nil => exact hs
  | cons p bs ih =>
    exact ih (fun q hq => hb q (by simp [hq])) (stateStep s p)
      (stateStep_stabilizes v s hs p (hb p (by simp)))

theorem witness_stabilizes (bs : Basis n) (v : Bits n → ℂ)
    (hb : ∀ p ∈ bs, (matrix p.2).mulVec v = v) (q : Label n) :
    (matrix (witness bs q)).mulVec v = v :=
  reduceState_stabilizes bs v hb (q,identityLabel) (by simp)

theorem reduce_stabilizes (bs : Basis n) (v : Bits n → ℂ)
    (hb : ∀ p ∈ bs, (matrix p.2).mulVec v = v) (q : Label n)
    (hq : (matrix q).mulVec v = v) : (matrix (reduce bs q)).mulVec v = v := by
  rw [reduce_matrix,← Matrix.mulVec_mulVec,witness_stabilizes bs v hb,hq]

theorem bitStep_zero (p : Fin n × Label n) : bitStep zeroBits p = zeroBits := rfl

theorem bitStep_xor (a b : Bits n) (p : Fin n × Label n) :
    bitStep (xorBits a b) p = xorBits (bitStep a p) (bitStep b p) := by
  funext i
  cases ha : a p.1 <;> cases hb : b p.1 <;>
    cases hai : a i <;> cases hbi : b i <;> cases hp : p.2.1 i <;>
    simp [bitStep,xorBits,ha,hb,hai,hbi,hp]

@[simp] theorem reduceBits_zero (bs : Basis n) : reduceBits bs zeroBits = zeroBits := by
  induction bs with
  | nil => rfl
  | cons p bs ih => exact ih

theorem reduceBits_xor (bs : Basis n) (a b : Bits n) :
    reduceBits bs (xorBits a b) = xorBits (reduceBits bs a) (reduceBits bs b) := by
  induction bs generalizing a b with
  | nil => rfl
  | cons p bs ih =>
    change reduceBits bs (bitStep (xorBits a b) p) = _
    rw [bitStep_xor,ih]
    rfl

theorem reduceBits_append (bs cs : Basis n) (a : Bits n) :
    reduceBits (bs ++ cs) a = reduceBits cs (reduceBits bs a) := List.foldl_append

def pivot (q : Label n) : ℕ := (List.ofFn q.1).findIdx id

theorem pivot_true (q : Label n) (h : pivot q < n) : q.1 ⟨pivot q,h⟩ = true := by
  have he := @List.findIdx_getElem Bool id (List.ofFn q.1) (by simpa [pivot] using h)
  simpa [pivot] using he

theorem no_pivot_zero (q : Label n) (h : ¬ pivot q < n) : q.1 = zeroBits := by
  have hl : pivot q ≤ n := by simpa [pivot] using (List.findIdx_le_length (xs := List.ofFn q.1) (p := id))
  have he : (List.ofFn q.1).findIdx id = (List.ofFn q.1).length := by
    simpa only [pivot,List.length_ofFn] using (show pivot q = n by omega)
  have hz := List.findIdx_eq_length.mp he
  funext i
  exact hz (q.1 i) (List.mem_ofFn.mpr ⟨i,rfl⟩)

def insert (bs : Basis n) (q : Label n) : Basis n :=
  let r := reduce bs q
  if h : pivot r < n then bs ++ [(⟨pivot r,h⟩,r)] else bs

theorem insert_preserves_zero (bs : Basis n) (q : Label n) (a : Bits n)
    (ha : reduceBits bs a = zeroBits) : reduceBits (insert bs q) a = zeroBits := by
  dsimp only [insert]
  split_ifs
  · rw [reduceBits_append,ha,reduceBits_zero]
  · exact ha

theorem insert_kills (bs : Basis n) (q : Label n) :
    reduceBits (insert bs q) q.1 = zeroBits := by
  dsimp only [insert]
  split_ifs with h
  · rw [reduceBits_append,← reduce_bits]
    change bitStep (reduce bs q).1 (⟨pivot (reduce bs q),h⟩,reduce bs q) = zeroBits
    simp [bitStep,pivot_true _ h]
  · rw [← reduce_bits]
    exact no_pivot_zero _ h

theorem insert_stabilizes (bs : Basis n) (v : Bits n → ℂ)
    (hb : ∀ p ∈ bs, (matrix p.2).mulVec v = v) (q : Label n)
    (hq : (matrix q).mulVec v = v) :
    ∀ p ∈ insert bs q, (matrix p.2).mulVec v = v := by
  dsimp only [insert]
  split_ifs
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hb p hp
    · have he := List.mem_singleton.mp hp
      subst p
      exact reduce_stabilizes bs v hb q hq
  · exact hb

def build (qs : List (Label n)) : Basis n := qs.foldl insert []

theorem fold_preserves_zero (qs : List (Label n)) (bs : Basis n) (a : Bits n)
    (ha : reduceBits bs a = zeroBits) : reduceBits (qs.foldl insert bs) a = zeroBits := by
  induction qs generalizing bs with
  | nil => exact ha
  | cons q qs ih => exact ih (insert bs q) (insert_preserves_zero bs q a ha)

theorem fold_kills (qs : List (Label n)) (bs : Basis n) :
    ∀ q ∈ qs, reduceBits (qs.foldl insert bs) q.1 = zeroBits := by
  induction qs generalizing bs with
  | nil => simp
  | cons q qs ih =>
    intro r hr
    rcases List.mem_cons.mp hr with he | hr
    · rw [he]
      exact fold_preserves_zero qs (insert bs q) q.1 (insert_kills bs q)
    · exact ih (insert bs q) r hr

theorem build_kills (qs : List (Label n)) :
    ∀ q ∈ qs, reduceBits (build qs) q.1 = zeroBits := fold_kills qs []

theorem fold_stabilizes (qs : List (Label n)) (v : Bits n → ℂ)
    (hq : ∀ q ∈ qs, (matrix q).mulVec v = v) (bs : Basis n)
    (hb : ∀ p ∈ bs, (matrix p.2).mulVec v = v) :
    ∀ p ∈ qs.foldl insert bs, (matrix p.2).mulVec v = v := by
  induction qs generalizing bs with
  | nil => exact hb
  | cons q qs ih =>
    exact ih (fun r hr => hq r (by simp [hr])) (insert bs q)
      (insert_stabilizes bs v hb q (hq q (by simp)))

theorem build_stabilizes (qs : List (Label n)) (v : Bits n → ℂ)
    (hq : ∀ q ∈ qs, (matrix q).mulVec v = v) :
    ∀ p ∈ build qs, (matrix p.2).mulVec v = v :=
  fold_stabilizes qs v hq [] (by simp)

end AmplitudeNorm.StabilizerElimination
