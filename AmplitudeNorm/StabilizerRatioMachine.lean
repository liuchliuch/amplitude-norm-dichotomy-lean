import AmplitudeNorm.StabilizerBasisMachine

/-! Actual polynomial-time zero-or-fourth-root amplitude-ratio queries from the
constructed eliminating basis, including exact support decisions. -/
noncomputable section
namespace AmplitudeNorm.StabilizerRatioMachine
open PauliCentralizer CliffordTableau StabilizerElimination StabilizerAmplitudeRatio StabilizerRowOperations
open StabilizerReduceMachine StabilizerBasisMachine
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives BinaryArithmetic
open RelationalOracle

abbrev Endpoints := List Bool × List Bool
def endpointEncoding : BitEncoding Endpoints := BitEncoding.bool.list.prod BitEncoding.bool.list

def rawQuery (p : Endpoints) : RawLabel :=
  (zipBits (fun p => p.1 ^^ p.2) p,p.1.map (fun _ => false),0)

theorem fp_rawQuery : FP endpointEncoding rawLabelEncoding rawQuery := by
  have hx := fp_zipBits (fun p => p.1 ^^ p.2)
  have hz := (fp_fst BitEncoding.bool.list BitEncoding.bool.list).comp
    (ListMapMachines.fp_map BitEncoding.bool BitEncoding.bool (fun _ => false)
      (fp_const _ BitEncoding.bool false))
  exact hx.pair (hz.pair (fp_const _ BitEncoding.nat 0))

theorem rawQuery_physical {n : ℕ} (y z : Bits n) :
    rawQuery (List.ofFn y,List.ofFn z) = encodeLabel (queryLabel y z) := by
  simp only [rawQuery,zipBits_ofFn,List.map_ofFn,Function.comp_def,encodeLabel,queryLabel]
  rfl

def rawPhase (p : RawLabel × List Bool) : ℕ :=
  (p.1.2.2 + 2 * rawDotCount (p.1.2.1,p.2)) % 4

theorem fp_rawPhase : FP (rawLabelEncoding.prod BitEncoding.bool.list) BitEncoding.nat rawPhase := by
  have hw := fp_fst rawLabelEncoding BitEncoding.bool.list
  have hz := fp_snd rawLabelEncoding BitEncoding.bool.list
  have hr := hw.comp (fp_snd BitEncoding.bool.list (BitEncoding.bool.list.prod BitEncoding.nat))
  have hb := hr.comp (fp_fst BitEncoding.bool.list BitEncoding.nat)
  have hk := hr.comp (fp_snd BitEncoding.bool.list BitEncoding.nat)
  have hd := (hb.pair hz).comp fp_rawDotCount
  have htwice := (hd.pair hd).comp fp_addition
  have hsum := (hk.pair htwice).comp fp_addition
  have hm := ((hsum.pair (fp_const _ BitEncoding.nat 4)).comp fp_division).comp
    (fp_snd BitEncoding.nat BitEncoding.nat)
  exact hm.congr (fun p => by simp [rawPhase,Function.comp_def,two_mul])

theorem rawPhase_physical {n : ℕ} (w : Label n) (z : Bits n) :
    rawPhase (encodeLabel w,List.ofFn z) = (phaseExponent w z).val := by
  simp only [rawPhase,encodeLabel,rawDotCount_ofFn,phaseExponent]

def rawRelative (p : RawBasis × Endpoints) : ℕ :=
  let s := rawReduceWith p.1 (rawQuery p.2)
  if s.1.1.any id then 0 else 1 + rawPhase (s.2,p.2.2)

theorem fp_rawRelative : FP (basisEncoding.prod endpointEncoding) BitEncoding.nat rawRelative := by
  have hb := fp_fst basisEncoding endpointEncoding
  have he := fp_snd basisEncoding endpointEncoding
  have hz := he.comp (fp_snd BitEncoding.bool.list BitEncoding.bool.list)
  have hs := (hb.pair (he.comp fp_rawQuery)).comp fp_rawReduceWith
  have hr := hs.comp (fp_fst rawLabelEncoding rawLabelEncoding)
  have hw := hs.comp (fp_snd rawLabelEncoding rawLabelEncoding)
  have ha := (hr.comp (fp_fst BitEncoding.bool.list (BitEncoding.bool.list.prod BitEncoding.nat))).comp
    (ListPredicateMachines.fp_any BitEncoding.bool id (fp_id BitEncoding.bool))
  have ht : FP (basisEncoding.prod endpointEncoding) BitEncoding.bool
      (fun p => decide (((rawReduceWith p.1 (rawQuery p.2)).1.1.any id) = true)) :=
    ha.congr (fun _ => by simp only [Function.comp_apply,Bool.decide_coe])
  have hv := ((hw.pair hz).comp fp_rawPhase).comp fp_successor
  exact (ht.ite (fp_const _ BitEncoding.nat 0) hv).congr
    (fun p => by simp [rawRelative,Function.comp_def,Nat.add_comm])

theorem rawRelative_le_four (p : RawBasis × Endpoints) : rawRelative p ≤ 4 := by
  dsimp only [rawRelative]
  split_ifs
  · omega
  · have h : rawPhase ((rawReduceWith p.1 (rawQuery p.2)).2,p.2.2) < 4 := Nat.mod_lt _ (by decide)
    omega

def phaseValue (k : ℕ) : ℂ := if k = 0 then 0 else Complex.I ^ (k-1)

theorem any_ofFn_false_iff {n : ℕ} (a : Bits n) : (List.ofFn a).any id = false ↔ a = zeroBits := by
  simp only [List.any_eq_false,List.mem_ofFn]
  constructor
  · intro h
    funext i
    have hi := h (a i) ⟨i,rfl⟩
    cases ha : a i <;> simp_all [zeroBits]
  · intro h
    subst a
    rintro b ⟨i,rfl⟩
    simp [zeroBits]

/-- Correctness of the concrete five-valued relative phase code. -/
theorem rawRelative_physical {n : ℕ} (bs : Basis n) (y z : Bits n) :
    phaseValue (rawRelative (encodeBasis bs,(List.ofFn y,List.ofFn z))) = relativePhase bs y z := by
  rw [rawRelative,rawQuery_physical,rawReduceWith_physical]
  change phaseValue (if (List.ofFn (reduce bs (queryLabel y z)).1).any id then 0
    else 1 + rawPhase (encodeLabel (witness bs (queryLabel y z)),List.ofFn z)) = _
  have he : (List.ofFn (reduce bs (queryLabel y z)).1).any id = false ↔
      reduceBits bs (xorBits y z) = zeroBits := by
    rw [any_ofFn_false_iff,reduce_bits]
    rfl
  by_cases hr : reduceBits bs (xorBits y z) = zeroBits
  · have hz := he.mpr hr
    simp only [hz,Bool.false_eq_true,ite_false]
    rw [rawPhase_physical]
    rw [relativePhase,ite_eq_left hr]
    simp [phaseValue]
  · have hn : (List.ofFn (reduce bs (queryLabel y z)).1).any id = true :=
      Bool.eq_true_of_not_eq_false (fun h => hr (he.mp h))
    simp only [hn,ite_true,phaseValue,ite_true]
    rw [relativePhase,ite_eq_right hr]

def rawRatio (p : List RawLabel × Endpoints) : ℕ := rawRelative (rawBuild p.1,p.2)

theorem fp_rawRatio : FP (rawLabelEncoding.list.prod endpointEncoding) BitEncoding.nat rawRatio :=
  (((fp_fst rawLabelEncoding.list endpointEncoding).comp fp_rawBuild).pair
    (fp_snd rawLabelEncoding.list endpointEncoding)).comp fp_rawRelative

theorem rawRatio_physical {n : ℕ} (qs : List (Label n)) (y z : Bits n) :
    phaseValue (rawRatio (qs.map encodeLabel,(List.ofFn y,List.ofFn z))) =
      relativePhase (build qs) y z := by
  rw [rawRatio,rawBuild_physical,rawRelative_physical]

end AmplitudeNorm.StabilizerRatioMachine
