import AmplitudeNorm.StabilizerReduceMachine

/-! Actual polynomial-time construction of an eliminating Pauli basis. The
materialized basis payload is bounded linearly in the processed input payload. -/
noncomputable section
namespace AmplitudeNorm.StabilizerBasisMachine
open CliffordTableau StabilizerElimination StabilizerReduceMachine
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open ListFlattenMachines MonomialMachineLists

def rawInsert (bs : RawBasis) (q : RawLabel) : RawBasis :=
  let r := rawReduce bs q
  if r.1.any id then bs ++ [(r.1.findIdx id,r)] else bs

theorem fp_rawInsert : FP (basisEncoding.prod rawLabelEncoding) basisEncoding
    (fun p => rawInsert p.1 p.2) := by
  have hb := fp_fst basisEncoding rawLabelEncoding
  have hr := fp_rawReduce
  have hx := hr.comp (fp_fst BitEncoding.bool.list (BitEncoding.bool.list.prod BitEncoding.nat))
  have ht : FP (basisEncoding.prod rawLabelEncoding) BitEncoding.bool
      (fun p => decide ((rawReduce p.1 p.2).1.any id = true)) :=
    (hx.comp (ListPredicateMachines.fp_any BitEncoding.bool id (fp_id BitEncoding.bool))).congr
      (fun _ => by simp only [Function.comp_apply,Bool.decide_coe])
  have hi := hx.comp StabilizerPivotSearch.fp_firstTrue
  have hp := hi.pair hr
  have hsingle := (hp.pair (fp_const _ basisEncoding [])).comp (ListMutationMachines.fp_cons pivotEncoding)
  exact ht.ite ((hb.pair hsingle).comp (ListMutationMachines.fp_append pivotEncoding)) hb

theorem rawInsert_payload (bs : RawBasis) (q : RawLabel) :
    payloadSize pivotEncoding (rawInsert bs q) ≤ payloadSize pivotEncoding bs +
      6 * (rawLabelEncoding.encode q).length + 9 := by
  have hr := rawReduce_code bs q
  have hl := (rawReduce_sizes bs q).1
  have hp : (BitEncoding.nat.encode ((rawReduce bs q).1.findIdx id)).length ≤
      (rawLabelEncoding.encode q).length := by
    have hi := encodeNat_length_le ((rawReduce bs q).1.findIdx id)
    have hf := List.findIdx_le_length (xs := (rawReduce bs q).1) (p := id)
    have hq := BitEncoding.list_length_le BitEncoding.bool q.1
    have he : (BitEncoding.bool.list.encode q.1).length ≤ (rawLabelEncoding.encode q).length := by
      simp only [rawLabelEncoding,BitEncoding.prod_length]
      omega
    omega
  have he : (pivotEncoding.encode ((rawReduce bs q).1.findIdx id,rawReduce bs q)).length ≤
      3 * (rawLabelEncoding.encode q).length + 4 := by
    simp only [pivotEncoding,BitEncoding.prod_length]
    omega
  dsimp only [rawInsert]
  split_ifs
  · rw [payloadSize_append]
    simp only [payloadSize_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,Nat.add_zero] at *
    omega
  · omega

theorem fold_payload (qs : List RawLabel) (bs : RawBasis) :
    payloadSize pivotEncoding (qs.foldl rawInsert bs) ≤ payloadSize pivotEncoding bs +
      6 * (qs.map (fun q => (rawLabelEncoding.encode q).length)).sum + 9 * qs.length := by
  induction qs generalizing bs with
  | nil => simp
  | cons q qs ih =>
    have h := ih (rawInsert bs q)
    have hs := rawInsert_payload bs q
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem prefix_code (qs : List RawLabel) (bs : RawBasis) (i : ℕ) :
    (basisEncoding.encode ((qs.take i).foldl rawInsert bs)).length ≤
      (Polynomial.C 30 * Polynomial.X + Polynomial.C 1).eval
        ((basisEncoding.prod rawLabelEncoding.list).encode (bs,qs)).length := by
  have h := fold_payload (qs.take i) bs
  have ht := sum_take_le (fun q => (rawLabelEncoding.encode q).length) qs i
  have hl : (qs.take i).length ≤ qs.length := by simp only [List.length_take]; exact Nat.min_le_right _ _
  have hb := payloadSize_le_word pivotEncoding bs
  have hq := payloadSize_le_word rawLabelEncoding qs
  rw [payloadSize_eq] at hq
  have hw := word_length_le_payload pivotEncoding ((qs.take i).foldl rawInsert bs)
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    BitEncoding.prod_length]
  change _ ≤ 30 * (2 * (basisEncoding.encode bs).length + (rawLabelEncoding.list.encode qs).length + 1) + 1
  change payloadSize pivotEncoding bs ≤ (basisEncoding.encode bs).length at hb
  change (basisEncoding.encode ((qs.take i).foldl rawInsert bs)).length ≤
    3 * payloadSize pivotEncoding ((qs.take i).foldl rawInsert bs) + 1 at hw
  omega

theorem fp_foldInsert : FP (basisEncoding.prod rawLabelEncoding.list) basisEncoding
    (fun p => p.2.foldl rawInsert p.1) :=
  ListFoldMachines.fp_foldl rawLabelEncoding basisEncoding rawInsert fp_rawInsert
    (Polynomial.C 30 * Polynomial.X + Polynomial.C 1) (fun bs qs i _ => prefix_code qs bs i)

def rawBuild (qs : List RawLabel) : RawBasis := qs.foldl rawInsert []

theorem fp_rawBuild : FP rawLabelEncoding.list basisEncoding rawBuild :=
  ((fp_const rawLabelEncoding.list basisEncoding []).pair (fp_id rawLabelEncoding.list)).comp fp_foldInsert

theorem any_pivot {n : ℕ} (r : Label n) :
    (List.ofFn r.1).any id = decide (pivot r < n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,List.any_eq_true]
  have he : pivot r < n ↔ ∃ b ∈ List.ofFn r.1, id b = true := by
    simpa [pivot] using (List.findIdx_lt_length (xs := List.ofFn r.1) (p := id))
  exact he.symm

theorem rawInsert_physical {n : ℕ} (bs : Basis n) (q : Label n) :
    rawInsert (encodeBasis bs) (encodeLabel q) = encodeBasis (StabilizerElimination.insert bs q) := by
  rw [rawInsert,rawReduce_physical]
  simp only [encodeLabel,any_pivot,decide_eq_true_eq]
  dsimp only [StabilizerElimination.insert]
  split_ifs with h
  · simp only [encodeBasis,List.map_append,List.map_singleton,encodePivot,pivot]
    rfl
  · rfl

theorem fold_physical {n : ℕ} (qs : List (Label n)) (bs : Basis n) :
    (qs.map encodeLabel).foldl rawInsert (encodeBasis bs) = encodeBasis (qs.foldl StabilizerElimination.insert bs) := by
  induction qs generalizing bs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons,List.foldl_cons,rawInsert_physical,ih]

theorem rawBuild_physical {n : ℕ} (qs : List (Label n)) :
    rawBuild (qs.map encodeLabel) = encodeBasis (build qs) := fold_physical qs []

end AmplitudeNorm.StabilizerBasisMachine
