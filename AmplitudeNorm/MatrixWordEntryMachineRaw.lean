import AmplitudeNorm.MatrixWordEntryMachine
import PlanarHom.ListMapMachines

/-! Total binary-natural-list interface to exact fixed matrix-word entries.
Invalid tags select the identity; valid compiler outputs retain exactly their
ordinary natural-number serialization. -/
noncomputable section
namespace AmplitudeNorm.MatrixWordEntryMachine
open PlanarHom Complexity ArithmeticCircuitPrimitives PairProjectionMachines
variable (F : AlgebraicDataField) {n t : ℕ}

/-- A finite decoding scan, with one extra letter representing the identity. -/
def decodeScan : List (Fin t) → ℕ → Fin (t + 1)
  | [], _ => Fin.last t
  | a :: rest, k => if k = a.val then a.castSucc else decodeScan rest k

def rawLetter (t : ℕ) (k : ℕ) : Fin (t + 1) := decodeScan (List.finRange t) k

 theorem fp_decodeScan (letters : List (Fin t)) :
    FP BitEncoding.nat (finEncoding (t + 1)) (decodeScan letters) := by
  induction letters with
  | nil => exact fp_const _ _ (Fin.last t)
  | cons a rest ih =>
    have ht := ((fp_id BitEncoding.nat).pair (fp_const _ BitEncoding.nat a.val)).comp
      NatListSumMachines.fp_equal
    exact ht.ite (fp_const _ _ a.castSucc) ih

 theorem fp_rawLetter : FP BitEncoding.nat (finEncoding (t + 1)) (rawLetter t) :=
  fp_decodeScan (List.finRange t)

 theorem decodeScan_present (letters : List (Fin t)) (a : Fin t) (ha : a ∈ letters) :
    decodeScan letters a.val = a.castSucc := by
  induction letters with
  | nil => simp at ha
  | cons b rest ih =>
    by_cases h : a = b
    · subst b; simp [decodeScan]
    · have hv : a.val ≠ b.val := fun hval => h (Fin.ext hval)
      simp only [List.mem_cons] at ha
      simp only [decodeScan, ite_eq_right hv]
      exact ih (ha.resolve_left h)

@[simp] theorem rawLetter_val (a : Fin t) : rawLetter t a.val = a.castSucc :=
  decodeScan_present _ a (List.mem_finRange _)

 theorem decodeScan_invalid (letters : List (Fin t)) (k : ℕ) (hk : t ≤ k) :
    decodeScan letters k = Fin.last t := by
  induction letters with
  | nil => rfl
  | cons a rest ih =>
    have h : k ≠ a.val := by omega
    simp [decodeScan, h, ih]

 theorem rawLetter_invalid (k : ℕ) (hk : t ≤ k) : rawLetter t k = Fin.last t :=
  decodeScan_invalid _ k hk

/-- The added letter is exactly the identity matrix, including for an empty
original alphabet. -/
def rawMatrices
    (C : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField) :
    Fin (t + 1) → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField :=
  Fin.lastCases 1 C

@[simp] theorem rawMatrices_castSucc
    (C : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField) (a : Fin t) :
    rawMatrices F C a.castSucc = C a := by simp [rawMatrices]

@[simp] theorem rawMatrices_last
    (C : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField) :
    rawMatrices F C (Fin.last t) = 1 := by simp [rawMatrices]

/-- Total exact evaluation on the actual binary-natural-list code. -/
def rawEntry
    (C : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField)
    (w : List ℕ) : F.fixedField :=
  ProjectiveWords.matrixWord (rawMatrices F C) (w.map (rawLetter t)) none none

 theorem fp_rawEntry
    (C : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField) :
    FP BitEncoding.nat.list F.fieldEncoding (rawEntry F C) :=
  (ListMapMachines.fp_map BitEncoding.nat (finEncoding (t + 1)) (rawLetter t) fp_rawLetter).comp
    (fp_firstEntry F (rawMatrices F C))

 theorem matrixWord_raw_map_val
    (C : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField)
    (w : List (Fin t)) :
    ProjectiveWords.matrixWord (rawMatrices F C) ((w.map Fin.val).map (rawLetter t)) =
      ProjectiveWords.matrixWord C w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, ProjectiveWords.matrixWord, rawLetter_val, rawMatrices_castSucc, ih]

/-- Direct correctness bridge for the output of the natural-tag compiler. -/
theorem rawEntry_map_val
    (C : Fin t → Matrix (Option (Fin n)) (Option (Fin n)) F.fixedField)
    (w : List (Fin t)) :
    rawEntry F C (w.map Fin.val) = ProjectiveWords.matrixWord C w none none := by
  unfold rawEntry
  rw [matrixWord_raw_map_val]

end AmplitudeNorm.MatrixWordEntryMachine
