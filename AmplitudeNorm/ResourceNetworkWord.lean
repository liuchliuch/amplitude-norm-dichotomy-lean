import AmplitudeNorm.ResourceNetworkMachine
import AmplitudeNorm.MatrixWordEntryMachineRaw

/-! Genuine polynomial-time serialization of every variable-length word over
any fixed finite family of actual forward physical gadgets. -/
noncomputable section
namespace AmplitudeNorm.ResourceNetworkMachine
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives MachineComposition
open RelationalOracle PhysicalCompilerWord
open MatrixWordEntryMachine (finEncoding)

private theorem list_size {α : Type} (e : BitEncoding α) (xs : List α) (B : ℕ)
    (h : ∀x∈xs,(e.encode x).length ≤ B) :
    (e.list.encode xs).length ≤ (3+2*B)*xs.length+1 := by
  have hs := ListMapMachines.sum_map_le_mul (fun x => (e.encode x).length) xs B h
  have hn := encodeNat_length_le xs.length
  rw [list_code_length]
  nlinarith

def arityBound (G : Library) : ℕ := ∑ i, G.arity i

def gateBound (G : Library) (W : ℕ) : ℕ :=
  2*G.gateCount + (3+2*W)*arityBound G + 2

theorem gate_size {G : Library} {w : ℕ} (g : PlacedGate G w) (W : ℕ) (hW : w ≤ W) :
    (rawGateCodec.encode (gateRaw g)).length ≤ gateBound G W := by
  have hi := encodeNat_length_le g.gate.val
  have ha : G.arity g.gate ≤ arityBound G :=
    Finset.single_le_sum (f := G.arity) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hp := list_size BitEncoding.nat (List.ofFn (fun j => (g.wires j).val)) W (by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact (encodeNat_length_le _).trans (Nat.le_of_lt ((g.wires j).isLt.trans_le hW)))
  simp only [List.length_ofFn] at hp
  simp only [rawGateCodec, gateRaw, BitEncoding.prod_length]
  have hm := Nat.mul_le_mul_left (3+2*W) ha
  dsimp only [gateBound]
  omega

/-- A code-size polynomial, including every original gate, address, endpoint,
and open port. The parameters W,L are physical-width and gate-count bounds. -/
def sizePolynomial (G : Library) (m n : ℕ) (W L : Polynomial ℕ) : Polynomial ℕ :=
  let gb := Polynomial.C (2*G.gateCount) +
    (Polynomial.C 3+Polynomial.C 2*W)*Polynomial.C (arityBound G)+Polynomial.C 2
  let gs := (Polynomial.C 3+Polynomial.C 2*gb)*L+1
  let bs := Polynomial.C 5*W+1
  let ps (r : ℕ) := (Polynomial.C 3+Polynomial.C 2*W)*Polynomial.C r+1
  Polynomial.C 2*(Polynomial.C 2*W +
    (Polynomial.C 2*gs+(Polynomial.C 2*bs+bs+1)+1)+1) +
      (Polynomial.C 2*ps m+ps n+1)+1

theorem raw_size {G : Library} {m n : ℕ} (T : Gadget G m n)
    (W L : Polynomial ℕ) (d : ℕ)
    (hw : T.width ≤ W.eval d) (hl : T.circuit.length ≤ L.eval d) :
    (codec.encode (raw T)).length ≤ (sizePolynomial G m n W L).eval d := by
  let w := W.eval d
  let l := L.eval d
  have hn := (encodeNat_length_le T.width).trans hw
  have hg := list_size rawGateCodec (T.circuit.map gateRaw) (gateBound G w) (by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    exact gate_size g w hw)
  simp only [List.length_map] at hg
  have hgl := Nat.mul_le_mul_left (3+2*gateBound G w) hl
  have hb (b : Bits T.width) : (BitEncoding.bool.list.encode (List.ofFn b)).length ≤ 5*w+1 := by
    have h := list_size BitEncoding.bool (List.ofFn b) 1 (by intro x _; simp [BitEncoding.bool])
    simp only [List.length_ofFn] at h
    omega
  have hp {a : ℕ} (e : Fin a ↪ Fin T.width) :
      (BitEncoding.nat.list.encode (List.ofFn (fun j => (e j).val))).length ≤ (3+2*w)*a+1 := by
    have h := list_size BitEncoding.nat (List.ofFn (fun j => (e j).val)) w (by
      intro x hx
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
      exact (encodeNat_length_le _).trans (Nat.le_of_lt ((e j).isLt.trans_le hw)))
    simpa only [List.length_ofFn] using h
  have hi := hb T.initialBits
  have hf := hb T.finalBits
  have hpi := hp T.inputPorts
  have hpo := hp T.outputPorts
  simp only [codec, raw, rawInstanceCodec, BitEncoding.prod_length]
  simp only [sizePolynomial, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_one]
  change _ ≤ 2*(2*w+(2*((3+2*(2*G.gateCount+(3+2*w)*arityBound G+2))*l+1)+
    (2*(5*w+1)+(5*w+1)+1)+1)+1)+(2*((3+2*w)*m+1)+((3+2*w)*n+1)+1)+1
  dsimp only [gateBound] at hg hgl
  dsimp only [w, l] at *
  omega

def dispatch {G : Library} {k t : ℕ} (letters : Fin t → Gadget G k k) :
    List (Fin t) → Raw → Fin t → Raw
  | [], r, _ => r
  | i::is, r, j => if j.val = i.val then extend (letters i) r else dispatch letters is r j

theorem fp_dispatch {G : Library} {k t : ℕ} (letters : Fin t → Gadget G k k)
    (is : List (Fin t)) : FP (codec.prod (finEncoding t)) codec
      (fun q => dispatch letters is q.1 q.2) := by
  have hr := fp_fst codec (finEncoding t)
  have hj := (fp_snd codec (finEncoding t)).comp MatrixWordEntryMachine.fp_fin_val
  induction is with
  | nil => exact hr
  | cons i is ih =>
    have ht := (hj.pair (fp_const _ BitEncoding.nat i.val)).comp NatListSumMachines.fp_equal
    exact ht.ite (hr.comp (fp_extend (letters i))) ih

theorem dispatch_present {G : Library} {k t : ℕ} (letters : Fin t → Gadget G k k)
    (is : List (Fin t)) (j : Fin t) (hj : j ∈ is) (r : Raw) :
    dispatch letters is r j = extend (letters j) r := by
  induction is with
  | nil => simp at hj
  | cons i is ih =>
    by_cases h : j = i
    · subst i; simp [dispatch]
    · have hv : j.val ≠ i.val := fun he => h (Fin.ext he)
      simp only [dispatch, ite_eq_right hv]
      exact ih ((List.mem_cons.mp hj).resolve_left h)

theorem fp_step {G : Library} {k t : ℕ} (letters : Fin t → Gadget G k k) :
    FP (codec.prod (finEncoding t)) codec (fun q => extend (letters q.2) q.1) :=
  (fp_dispatch letters (List.finRange t)).congr
    (fun q => dispatch_present letters _ q.2 (List.mem_finRange _) q.1)

/-- The execution order is the reverse of matrix-word notation. -/
theorem fold_reverse_raw {G : Library} {k t : ℕ} (letters : Fin t → Gadget G k k)
    (w : List (Fin t)) :
    w.reverse.foldl (fun r i => extend (letters i) r) (raw (identity G k)) =
      raw (compile letters w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    exact extend_raw _ _

def wordWidth {G : Library} {k t : ℕ} (letters : Fin t → Gadget G k k) : Polynomial ℕ :=
  Polynomial.C k + Polynomial.C (∑ i, (letters i).width)*Polynomial.X

def wordGates {G : Library} {k t : ℕ} (letters : Fin t → Gadget G k k) : Polynomial ℕ :=
  Polynomial.C (∑ i, (letters i).circuit.length)*Polynomial.X

def wordSize {G : Library} {k t : ℕ} (letters : Fin t → Gadget G k k) : Polynomial ℕ :=
  sizePolynomial G k k (wordWidth letters) (wordGates letters)

theorem word_size {G : Library} {k t : ℕ} (letters : Fin t → Gadget G k k)
    (w : List (Fin t)) :
    (codec.encode (raw (compile letters w))).length ≤ (wordSize letters).eval w.length := by
  apply raw_size
  · rw [compile_width]
    have h := ListMapMachines.sum_map_le_mul (fun i => (letters i).width) w
      (∑ i, (letters i).width) (fun i _ =>
        Finset.single_le_sum (f := fun j => (letters j).width) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    simp only [wordWidth, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    nlinarith
  · simpa only [wordGates, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using
      compile_length_bound letters (∑ i, (letters i).circuit.length)
        (fun i => Finset.single_le_sum (f := fun j => (letters j).circuit.length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) w

abbrev Input (G : Library) (k t : ℕ) := {q : Raw × List (Fin t) // q.1 = raw (identity G k)}
def inputCodec (G : Library) (k t : ℕ) : BitEncoding (Input G k t) :=
  (codec.prod (finEncoding t).list).restrict (fun q => q.1 = raw (identity G k))

theorem prefix_size {G : Library} {k t : ℕ} (letters : Fin t → Gadget G k k)
    (q : Input G k t) (i : ℕ) :
    (codec.encode ((q.val.2.take i).foldl (fun r a => extend (letters a) r) q.val.1)).length ≤
      (wordSize letters).eval ((inputCodec G k t).encode q).length := by
  rw [q.property]
  have he := fold_reverse_raw letters (q.val.2.take i).reverse
  simp only [List.reverse_reverse] at he
  rw [he]
  apply (word_size letters _).trans
  apply natPolynomial_monotone
  have hl := BitEncoding.list_length_le (finEncoding t) q.val.2
  change _ ≤ ((codec.prod (finEncoding t).list).encode q.val).length
  rw [BitEncoding.prod_length]
  simp only [List.length_reverse, List.length_take]
  omega

theorem fp_run {G : Library} {k t : ℕ} (letters : Fin t → Gadget G k k) :
    FP (inputCodec G k t) codec
      (fun q => q.val.2.foldl (fun r i => extend (letters i) r) q.val.1) :=
  ⟨ListFoldMachines.computerOn (inputCodec G k t) (finEncoding t) codec
    (fun r i => extend (letters i) r) (fun q => q.val.1) (fun q => q.val.2)
    (fun _ => rfl) (Classical.choice (fp_step letters)) (wordSize letters)
    (fun q i _ => prefix_size letters q i)⟩

/-- A genuine finite Turing machine emits the complete raw gadget, including
all deferred ancilla initialization/postselection and current ordered ports. -/
theorem fp_compile {G : Library} {k t : ℕ} (letters : Fin t → Gadget G k k) :
    FP (finEncoding t).list codec (fun w => raw (compile letters w)) := by
  let prepare : List (Fin t) → Input G k t := fun w => ⟨(raw (identity G k),w.reverse),rfl⟩
  have hp : FP (finEncoding t).list (inputCodec G k t) prepare :=
    ((fp_const (finEncoding t).list codec (raw (identity G k))).pair
      (ListReverseMachines.fp_reverse (finEncoding t))).transportOutput (fun _ => rfl)
  exact (hp.comp (fp_run letters)).congr (fun w => fold_reverse_raw letters w)

end AmplitudeNorm.ResourceNetworkMachine
