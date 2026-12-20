import AmplitudeNorm.BackwardStateHeight
import PlanarHom.FixedVectorMachines
import PlanarHom.ConditionalMachines
import PlanarHom.NatListSumMachines
import PlanarHom.RestrictedListFoldMachines
import PlanarHom.ListReverseMachines

/-! Genuine polynomial-time evaluation of fixed number-field matrix words.
The machine keeps an unnormalized vector, so singular matrices and zero
intermediate coordinates require no special cases or promises. -/
noncomputable section
namespace AmplitudeNorm.MatrixWordEntryMachine
open scoped BigOperators
open Matrix
open PlanarHom Complexity ArithmeticCircuitPrimitives PairProjectionMachines MachineComposition
variable (F : AlgebraicDataField) {n t : ℕ}

/-- An alphabet index is its ordinary binary natural-number code. -/
def finEncoding (t : ℕ) : BitEncoding (Fin t) where
  encode i := BitEncoding.nat.encode i.val
  decode s := do
    let k ← BitEncoding.nat.decode s
    if h : k < t then some ⟨k,h⟩ else none
  decode_encode i := by simp [BitEncoding.nat.decode_encode, i.isLt]

 theorem fp_fin_val : FP (finEncoding t) BitEncoding.nat (fun i => i.val) :=
  fp_code_view _ _ _ (fun _ => rfl)

abbrev vectorEncoding := F.fieldEncoding.vector n

private theorem fp_sum {α β : Type} (ea : BitEncoding α) (s : Finset β)
    (f : α → β → F.fixedField) (hf : ∀ i, FP ea F.fieldEncoding (fun x => f x i)) :
    FP ea F.fieldEncoding (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fp_const ea F.fieldEncoding 0
  | @insert i s hi ih =>
    exact (((hf i).pair ih).comp F.fp_field_addition).congr (fun x => by simp [hi])

/-- Each fixed linear transformation is compiled from actual field operations. -/
theorem fp_mulVec (M : Matrix (Fin n) (Fin n) F.fixedField) :
    FP (vectorEncoding F) (vectorEncoding F) (fun v => M *ᵥ v) := by
  apply FixedVectorMachines.fp_assemble
  intro i
  change FP (vectorEncoding F) F.fieldEncoding (fun v => ∑ j, M i j * v j)
  apply fp_sum
  intro j
  exact ((fp_const (vectorEncoding F) F.fieldEncoding (M i j)).pair
    (FixedVectorMachines.fp_coordinate F.fieldEncoding n j)).comp F.fp_field_multiplication

def select (M : Fin t → Matrix (Fin n) (Fin n) F.fixedField) :
    List (Fin t) → (Fin n → F.fixedField) → Fin t → (Fin n → F.fixedField)
  | [], v, _ => v
  | a :: rest, v, b => if b.val = a.val then M a *ᵥ v else select M rest v b

 theorem fp_select (M : Fin t → Matrix (Fin n) (Fin n) F.fixedField)
    (letters : List (Fin t)) :
    FP ((vectorEncoding F).prod (finEncoding t)) (vectorEncoding F)
      (fun q => select F M letters q.1 q.2) := by
  have hv := fp_fst (vectorEncoding F (n := n)) (finEncoding t)
  have hi := (fp_snd (vectorEncoding F (n := n)) (finEncoding t)).comp fp_fin_val
  induction letters with
  | nil => exact hv
  | cons a rest ih =>
    have ht := (hi.pair (fp_const _ BitEncoding.nat a.val)).comp NatListSumMachines.fp_equal
    exact ht.ite (hv.comp (fp_mulVec F (M a))) ih

 theorem select_present (M : Fin t → Matrix (Fin n) (Fin n) F.fixedField)
    (letters : List (Fin t)) (a : Fin t) (ha : a ∈ letters) (v : Fin n → F.fixedField) :
    select F M letters v a = M a *ᵥ v := by
  induction letters with
  | nil => simp at ha
  | cons b rest ih =>
    by_cases h : a = b
    · subst b; simp [select]
    · have hv : a.val ≠ b.val := fun hval => h (Fin.ext hval)
      simp only [List.mem_cons] at ha
      simp only [select, ite_eq_right hv]
      exact ih (ha.resolve_left h)

/-- The variable letter is decoded by a fixed finite dispatch program. -/
theorem fp_step (M : Fin t → Matrix (Fin n) (Fin n) F.fixedField) :
    FP ((vectorEncoding F).prod (finEncoding t)) (vectorEncoding F)
      (fun q => M q.2 *ᵥ q.1) :=
  (fp_select F M (List.finRange t)).congr
    (fun q => select_present F M _ q.2 (List.mem_finRange _) q.1)

 theorem fold_reverse (M : Fin t → Matrix (Fin n) (Fin n) F.fixedField)
    (v : Fin n → F.fixedField) (w : List (Fin t)) :
    w.reverse.foldl (fun x a => M a *ᵥ x) v =
      F.matrixWordVector n M (fun _ : Unit => v) w () := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      AlgebraicDataField.matrixWordVector, ih]

abbrev Input (v : Fin n → F.fixedField) :=
  {q : (Fin n → F.fixedField) × List (Fin t) // q.1 = v}

def inputEncoding (v : Fin n → F.fixedField) : BitEncoding (Input F (t := t) v) :=
  ((vectorEncoding F).prod (finEncoding t).list).restrict (fun q => q.1 = v)

def prefixPolynomial (M : Fin t → Matrix (Fin n) (Fin n) F.fixedField)
    (v : Fin n → F.fixedField) : Polynomial ℕ :=
  Polynomial.C (2 * Nat.size n + 1 + n) + Polynomial.C (2 * n) *
    F.matrixWordHeightPolynomial n M (fun _ : Unit => v)

 theorem prefix_size (M : Fin t → Matrix (Fin n) (Fin n) F.fixedField)
    (v : Fin n → F.fixedField) (q : Input F (t := t) v) (i : ℕ) :
    ((vectorEncoding F).encode ((q.val.2.take i).foldl (fun x a => M a *ᵥ x) q.val.1)).length ≤
      (prefixPolynomial F M v).eval ((inputEncoding F v).encode q).length := by
  let w := (q.val.2.take i).reverse
  have he : (q.val.2.take i).foldl (fun x a => M a *ᵥ x) q.val.1 =
      F.matrixWordVector n M (fun _ : Unit => v) w () := by
    rw [q.property]
    simpa only [w, List.reverse_reverse] using fold_reverse F M v w
  rw [he]
  have hw : w.length ≤ ((inputEncoding F v).encode q).length := by
    have hl := BitEncoding.list_length_le (finEncoding t) q.val.2
    change _ ≤ (((vectorEncoding F).prod (finEncoding t).list).encode q.val).length
    rw [BitEncoding.prod_length]
    simp only [w, List.length_reverse, List.length_take]
    omega
  have hc (j : Fin n) := (F.matrixWordVector_encoding_length_le n M
    (fun _ : Unit => v) w () j).trans (natPolynomial_monotone _ hw)
  have hv := F.field_vector_length_le _ hc
  simpa only [prefixPolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hv

/-- Real variable-length TM2 fold with a polynomial bound for every prefix. -/
theorem fp_run (M : Fin t → Matrix (Fin n) (Fin n) F.fixedField)
    (v : Fin n → F.fixedField) :
    FP (inputEncoding F (t := t) v) (vectorEncoding F)
      (fun q => q.val.2.foldl (fun x a => M a *ᵥ x) q.val.1) := by
  exact ⟨ListFoldMachines.computerOn (inputEncoding F v) (finEncoding t) (vectorEncoding F)
    (fun x a => M a *ᵥ x) (fun q => q.val.1) (fun q => q.val.2) (fun _ => rfl)
    (Classical.choice (fp_step F M)) (prefixPolynomial F M v)
    (fun q i _ => prefix_size F M v q i)⟩

/-- Exact fixed-dimensional homogeneous vector evaluation in genuine FP. -/
theorem fp_matrixWordVector (M : Fin t → Matrix (Fin n) (Fin n) F.fixedField)
    (v : Fin n → F.fixedField) :
    FP (finEncoding t).list (vectorEncoding F)
      (fun w => F.matrixWordVector n M (fun _ : Unit => v) w ()) := by
  let prepare : List (Fin t) → Input F (t := t) v := fun w => ⟨(v,w.reverse),rfl⟩
  have hp : FP (finEncoding t).list (inputEncoding F v) prepare :=
    ((fp_const (finEncoding t).list (vectorEncoding F) v).pair
      (ListReverseMachines.fp_reverse (finEncoding t))).transportOutput (fun _ => rfl)
  exact (hp.comp (fp_run F M v)).congr (fun w => fold_reverse F M v w)

 theorem matrixWord_eq_prod
    (C : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField)
    (w : List (Fin t)) : ProjectiveWords.matrixWord C w = (w.map C).prod := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ProjectiveWords.matrixWord, ih]

/-- Any entry of any word over fixed number-field matrices is genuinely FP.
No inverse, determinant, or intermediate nonzero condition is assumed. -/
theorem fp_matrixWordEntry
    (C : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField)
    (i j : Option (Fin n)) :
    FP (finEncoding t).list F.fieldEncoding
      (fun w => ProjectiveWords.matrixWord C w i j) := by
  let e := finSuccEquiv n
  let M := fun a x y => C a (e x) (e y)
  let v : Fin (n + 1) → F.fixedField := fun x => (Pi.single j (1 : F.fixedField) : Option (Fin n) → F.fixedField) (e x)
  have h := (fp_matrixWordVector F M v).comp
    (FixedVectorMachines.fp_coordinate F.fieldEncoding (n + 1) (e.symm i))
  apply h.congr
  intro w
  have he := F.matrixWordVector_reindex (n + 1) e C
    (fun _ : Unit => (Pi.single j (1 : F.fixedField) : Option (Fin n) → F.fixedField)) w () (e.symm i)
  simpa [M, v, Function.comp_def, Matrix.mulVec_single,
    ← matrixWord_eq_prod F C w] using he

/-- The first initialized basis amplitude used in the contracting compiler. -/
theorem fp_firstEntry
    (C : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField) :
    FP (finEncoding t).list F.fieldEncoding
      (fun w => ProjectiveWords.matrixWord C w none none) :=
  fp_matrixWordEntry F C none none

end AmplitudeNorm.MatrixWordEntryMachine
