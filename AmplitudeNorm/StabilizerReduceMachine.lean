import AmplitudeNorm.StabilizerAmplitudeRatio

/-! Actual TM2 phase-aware row reduction, retaining the complete translation
witness. All intermediate materialized row lengths have a linear bit bound. -/
noncomputable section
namespace AmplitudeNorm.StabilizerReduceMachine
open CliffordTableau CliffordTableauRun StabilizerElimination StabilizerRowOperations
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives
open MonomialMachineLists RelationalOracle

abbrev RawPivot := ℕ × RawLabel
abbrev RawBasis := List RawPivot
abbrev RawState := RawLabel × RawLabel

def pivotEncoding : BitEncoding RawPivot := BitEncoding.nat.prod rawLabelEncoding
def basisEncoding : BitEncoding RawBasis := pivotEncoding.list
def stateEncoding : BitEncoding RawState := rawLabelEncoding.prod rawLabelEncoding

def SizeInvariant (s t : RawLabel) : Prop :=
  t.1.length = s.1.length ∧ t.2.1.length = s.2.1.length ∧ (t.2.2 = s.2.2 ∨ t.2.2 < 4)

theorem size_refl (s : RawLabel) : SizeInvariant s s := ⟨rfl,rfl,Or.inl rfl⟩
theorem size_trans {s t u : RawLabel} (h : SizeInvariant s t) (k : SizeInvariant t u) :
    SizeInvariant s u := by
  refine ⟨k.1.trans h.1,k.2.1.trans h.2.1,?_⟩
  rcases k.2.2 with he | he
  · rw [he]; exact h.2.2
  · exact Or.inr he

theorem size_code {s t : RawLabel} (h : SizeInvariant s t) :
    (rawLabelEncoding.encode t).length ≤ (rawLabelEncoding.encode s).length + 3 := by
  have hp : (BitEncoding.nat.encode t.2.2).length ≤ (BitEncoding.nat.encode s.2.2).length + 3 := by
    rcases h.2.2 with he | he
    · rw [he]; omega
    · have hh (k : ℕ) (hk : k < 4) : (BitEncoding.nat.encode k).length ≤ 3 := by
        interval_cases k <;> decide
      have := hh _ he
      omega
  simp only [rawLabelEncoding,BitEncoding.prod_length,bool_list_code_length,h.1,h.2.1]
  omega

def rawStep (s : RawState) (p : RawPivot) : RawState :=
  if lookup s.1.1 p.1 false then (rawMultiply (s.1,p.2),rawMultiply (s.2,p.2)) else s

theorem fp_rawStep : FP (stateEncoding.prod pivotEncoding) stateEncoding (fun p => rawStep p.1 p.2) := by
  have hs := fp_fst stateEncoding pivotEncoding
  have hp := fp_snd stateEncoding pivotEncoding
  have ha := hs.comp (fp_fst rawLabelEncoding rawLabelEncoding)
  have hb := hs.comp (fp_snd rawLabelEncoding rawLabelEncoding)
  have hx := ha.comp (fp_fst BitEncoding.bool.list (BitEncoding.bool.list.prod BitEncoding.nat))
  have hi := hp.comp (fp_fst BitEncoding.nat rawLabelEncoding)
  have hr := hp.comp (fp_snd BitEncoding.nat rawLabelEncoding)
  have ht : FP (stateEncoding.prod pivotEncoding) BitEncoding.bool
      (fun p => decide (lookup p.1.1.1 p.2.1 false = true)) :=
    ((hx.pair hi).comp (fp_lookup BitEncoding.bool false)).congr (fun _ => by simp)
  exact ht.ite (((ha.pair hr).comp fp_rawMultiply).pair ((hb.pair hr).comp fp_rawMultiply)) hs

theorem rawStep_sizes (s : RawState) (p : RawPivot) :
    SizeInvariant s.1 (rawStep s p).1 ∧ SizeInvariant s.2 (rawStep s p).2 := by
  unfold rawStep
  split_ifs
  · exact ⟨⟨(rawMultiply_lengths _).1,(rawMultiply_lengths _).2.1,Or.inr (rawMultiply_lengths _).2.2⟩,
      ⟨(rawMultiply_lengths _).1,(rawMultiply_lengths _).2.1,Or.inr (rawMultiply_lengths _).2.2⟩⟩
  · exact ⟨size_refl _,size_refl _⟩

def rawReduceState (bs : RawBasis) (s : RawState) : RawState := bs.foldl rawStep s

theorem rawReduceState_sizes (bs : RawBasis) (s : RawState) :
    SizeInvariant s.1 (rawReduceState bs s).1 ∧ SizeInvariant s.2 (rawReduceState bs s).2 := by
  induction bs generalizing s with
  | nil => exact ⟨size_refl _,size_refl _⟩
  | cons p bs ih =>
    have h := ih (rawStep s p)
    have hs := rawStep_sizes s p
    exact ⟨size_trans hs.1 h.1,size_trans hs.2 h.2⟩

theorem rawReduceState_code (bs : RawBasis) (s : RawState) :
    (stateEncoding.encode (rawReduceState bs s)).length ≤ (stateEncoding.encode s).length + 9 := by
  have h := rawReduceState_sizes bs s
  have h1 := size_code h.1
  have h2 := size_code h.2
  simp only [stateEncoding,BitEncoding.prod_length]
  omega

theorem fp_rawReduceState : FP (stateEncoding.prod basisEncoding) stateEncoding
    (fun p => rawReduceState p.2 p.1) := by
  apply ListFoldMachines.fp_foldl pivotEncoding stateEncoding rawStep fp_rawStep
    (Polynomial.X + Polynomial.C 9)
  intro s bs i hi
  have h := rawReduceState_code (bs.take i) s
  change (stateEncoding.encode (rawReduceState (bs.take i) s)).length ≤ _
  simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,BitEncoding.prod_length]
  omega

def identityRaw (q : RawLabel) : RawLabel :=
  (q.1.map (fun _ => false),q.1.map (fun _ => false),0)

theorem fp_identityRaw : FP rawLabelEncoding rawLabelEncoding identityRaw := by
  have hx := fp_fst BitEncoding.bool.list (BitEncoding.bool.list.prod BitEncoding.nat)
  have hz := hx.comp (ListMapMachines.fp_map BitEncoding.bool BitEncoding.bool (fun _ => false)
    (fp_const _ BitEncoding.bool false))
  exact hz.pair (hz.pair (fp_const _ BitEncoding.nat 0))

def rawReduceWith (bs : RawBasis) (q : RawLabel) : RawState := rawReduceState bs (q,identityRaw q)
def rawReduce (bs : RawBasis) (q : RawLabel) : RawLabel := (rawReduceWith bs q).1
def rawWitness (bs : RawBasis) (q : RawLabel) : RawLabel := (rawReduceWith bs q).2

theorem fp_rawReduceWith : FP (basisEncoding.prod rawLabelEncoding) stateEncoding
    (fun p => rawReduceWith p.1 p.2) := by
  have hb := fp_fst basisEncoding rawLabelEncoding
  have hq := fp_snd basisEncoding rawLabelEncoding
  have hs := hq.pair (hq.comp fp_identityRaw)
  exact (hs.pair hb).comp fp_rawReduceState

theorem fp_rawReduce : FP (basisEncoding.prod rawLabelEncoding) rawLabelEncoding
    (fun p => rawReduce p.1 p.2) := fp_rawReduceWith.comp (fp_fst rawLabelEncoding rawLabelEncoding)
theorem fp_rawWitness : FP (basisEncoding.prod rawLabelEncoding) rawLabelEncoding
    (fun p => rawWitness p.1 p.2) := fp_rawReduceWith.comp (fp_snd rawLabelEncoding rawLabelEncoding)

theorem rawReduce_sizes (bs : RawBasis) (q : RawLabel) : SizeInvariant q (rawReduce bs q) :=
  (rawReduceState_sizes bs (q,identityRaw q)).1

theorem rawReduce_code (bs : RawBasis) (q : RawLabel) :
    (rawLabelEncoding.encode (rawReduce bs q)).length ≤ (rawLabelEncoding.encode q).length + 3 :=
  size_code (rawReduce_sizes bs q)

def encodePivot {n : ℕ} (p : Fin n × Label n) : RawPivot := (p.1.val,encodeLabel p.2)
def encodeBasis {n : ℕ} (bs : Basis n) : RawBasis := bs.map encodePivot

theorem rawStep_physical {n : ℕ} (s : Label n × Label n) (p : Fin n × Label n) :
    rawStep (encodeLabel s.1,encodeLabel s.2) (encodePivot p) =
      (encodeLabel (stateStep s p).1,encodeLabel (stateStep s p).2) := by
  simp only [rawStep,encodePivot,encodeLabel,lookup_ofFn,stateStep]
  split_ifs
  · exact congrArg₂ Prod.mk (rawMultiply_physical s.1 p.2) (rawMultiply_physical s.2 p.2)
  · rfl

theorem rawReduceState_physical {n : ℕ} (bs : Basis n) (s : Label n × Label n) :
    rawReduceState (encodeBasis bs) (encodeLabel s.1,encodeLabel s.2) =
      (encodeLabel (reduceState bs s).1,encodeLabel (reduceState bs s).2) := by
  induction bs generalizing s with
  | nil => rfl
  | cons p bs ih =>
    change rawReduceState (encodeBasis bs)
      (rawStep (encodeLabel s.1,encodeLabel s.2) (encodePivot p)) = _
    rw [rawStep_physical,ih]
    rfl

theorem identityRaw_physical {n : ℕ} (q : Label n) :
    identityRaw (encodeLabel q) = encodeLabel (identityLabel (n := n)) := by
  simp only [identityRaw,encodeLabel,List.map_ofFn,Function.comp_def,identityLabel]
  rfl

theorem rawReduceWith_physical {n : ℕ} (bs : Basis n) (q : Label n) :
    rawReduceWith (encodeBasis bs) (encodeLabel q) =
      (encodeLabel (reduce bs q),encodeLabel (witness bs q)) := by
  rw [rawReduceWith,identityRaw_physical]
  exact rawReduceState_physical bs (q,identityLabel)

theorem rawReduce_physical {n : ℕ} (bs : Basis n) (q : Label n) :
    rawReduce (encodeBasis bs) (encodeLabel q) = encodeLabel (reduce bs q) :=
  congrArg Prod.fst (rawReduceWith_physical bs q)

theorem rawWitness_physical {n : ℕ} (bs : Basis n) (q : Label n) :
    rawWitness (encodeBasis bs) (encodeLabel q) = encodeLabel (witness bs q) :=
  congrArg Prod.snd (rawReduceWith_physical bs q)

end AmplitudeNorm.StabilizerReduceMachine
