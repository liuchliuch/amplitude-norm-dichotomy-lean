import AmplitudeNorm.CliffordAnchorTransition

/-! Variable-circuit iteration with explicit polynomial bounds for every actual
materialized state prefix, even on malformed encodings. -/
noncomputable section
namespace AmplitudeNorm.CliffordAnchorFold
open CliffordTableau CliffordAnchorSemantics CliffordAnchorTransition
open PlanarHom Complexity PairProjectionMachines ArithmeticCircuitPrimitives RelationalOracle
open ListFlattenMachines MonomialMachinePlacement

variable (G : Library) (D : DiagonalUnaryFrame)
variable (hD : ∀ g, IsClifford (D.conjugate (G.matrix g)))

def rowSize (rs : List RawLabel) : ℕ := (rs.map (fun q => (rawLabelEncoding.encode q).length)).sum

def weight (s : RawState G) : ℕ := rowSize s.1 + s.1.length + s.2.1.length + s.2.2.length

theorem updateRows_size (rs : List RawLabel) (p : RawGate) :
    rowSize (updateRows G D hD rs p) ≤ rowSize rs + 3 * rs.length := by
  induction rs with
  | nil => simp [updateRows,rowSize]
  | cons q qs ih =>
    have hs := StabilizerReduceMachine.size_code
      (s := q) (t := CliffordTableau.step G D hD q p)
      (CliffordTableau.selectRows_sizes G D hD Finset.univ.toList q p)
    simp only [updateRows,List.map_cons,rowSize,List.sum_cons,List.length_cons] at *
    omega

theorem branch_size (r : Pattern G) (s : RawState G) (p : RawGate) :
    (branch G D hD r s p).1.length = s.1.length ∧
    weight G (branch G D hD r s p) ≤ weight G s + 3*s.1.length+1 := by
  have hs := updateRows_size G D hD s.1 p
  simp only [CliffordAnchorTransition.branch,weight,updateRows,List.length_map,patch_length,List.length_append,
    List.length_singleton]
  dsimp only [updateRows] at hs
  refine ⟨trivial,?_⟩
  omega

theorem selectRows_size (rs : List (Pattern G)) (s : RawState G) (p : RawGate) :
    (selectRows G D hD rs s p).1.length = s.1.length ∧
    weight G (selectRows G D hD rs s p) ≤ weight G s + 3*s.1.length+1 := by
  induction rs with
  | nil =>
    refine ⟨rfl,?_⟩
    change weight G s ≤ weight G s + 3*s.1.length+1
    omega
  | cons r rs ih =>
    simp only [CliffordAnchorTransition.selectRows]
    split_ifs
    · exact branch_size G D hD r s p
    · exact ih

def rawRun (s : RawState G) (gs : List RawGate) : RawState G := gs.foldl (rawStep G D hD) s

theorem rawRun_size (s : RawState G) (gs : List RawGate) :
    (rawRun G D hD s gs).1.length = s.1.length ∧
    weight G (rawRun G D hD s gs) ≤ weight G s + (3*s.1.length+1)*gs.length := by
  induction gs generalizing s with
  | nil => simp [rawRun]
  | cons p ps ih =>
    have hs := selectRows_size G D hD Finset.univ.toList s p
    change (rawStep G D hD s p).1.length = s.1.length ∧
      weight G (rawStep G D hD s p) ≤ weight G s + 3*s.1.length+1 at hs
    have hr := ih (rawStep G D hD s p)
    change (rawRun G D hD (rawStep G D hD s p) ps).1.length = s.1.length ∧
      weight G (rawRun G D hD (rawStep G D hD s p) ps) ≤ weight G s + (3*s.1.length+1)*(p::ps).length
    refine ⟨hr.1.trans hs.1,?_⟩
    rw [hs.1] at hr
    simp only [List.length_cons]
    nlinarith [hr.2,hs.2]

theorem weight_le_code (s : RawState G) : weight G s ≤ ((stateEncoding G).encode s).length := by
  have hr := payloadSize_le_word rawLabelEncoding s.1
  have ha := BitEncoding.list_length_le BitEncoding.bool s.2.1
  have hw := BitEncoding.list_length_le (patternEncoding G) s.2.2
  rw [payloadSize_eq] at hr
  simp only [stateEncoding,BitEncoding.prod_length,weight,rowSize]
  omega

theorem code_le_weight (s : RawState G) : ((stateEncoding G).encode s).length ≤
    (36 + 6 * CliffordFiniteEncoding.codeBound (Pattern G)) * (weight G s + 1) := by
  let M := CliffordFiniteEncoding.codeBound (Pattern G)
  have hr := word_length_le_payload rawLabelEncoding s.1
  have ha := word_length_le_payload BitEncoding.bool s.2.1
  have hw := word_length_le_payload (patternEncoding G) s.2.2
  have hm : (s.2.2.map (fun r => ((patternEncoding G).encode r).length)).sum ≤ M*s.2.2.length := by
    induction s.2.2 with
    | nil => simp
    | cons r rs ih =>
      have h := CliffordFiniteEncoding.code_length_le (Pattern G) r
      change ((patternEncoding G).encode r).length ≤ M at h
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      nlinarith
  rw [payloadSize_eq] at hr ha hw
  have hab : (s.2.1.map (fun b => (BitEncoding.bool.encode b).length)).sum = s.2.1.length := by
    simp [BitEncoding.bool]
  rw [hab] at ha
  change _ ≤ (36+6*M)*(weight G s+1)
  simp only [stateEncoding,BitEncoding.prod_length,weight,rowSize]
  nlinarith [Nat.zero_le (M * rowSize s.1),Nat.zero_le (M*s.1.length),Nat.zero_le (M*s.2.1.length)]

def runBound : Polynomial ℕ :=
  Polynomial.C (108 + 18 * CliffordFiniteEncoding.codeBound (Pattern G)) * (Polynomial.X+1)^2

theorem prefix_code (s : RawState G) (gs : List RawGate) (i : ℕ) :
    ((stateEncoding G).encode (rawRun G D hD s (gs.take i))).length ≤
      (runBound G).eval (((stateEncoding G).prod rawGateCodec.list).encode (s,gs)).length := by
  let N := (((stateEncoding G).prod rawGateCodec.list).encode (s,gs)).length
  have hn : N = 2*((stateEncoding G).encode s).length + (rawGateCodec.list.encode gs).length + 1 :=
    BitEncoding.prod_length _ _ _
  have hs := weight_le_code G s
  have hl := BitEncoding.list_length_le rawGateCodec gs
  have hi : (gs.take i).length ≤ gs.length := by simp only [List.length_take]; exact Nat.min_le_right _ _
  have hw := (rawRun_size G D hD s (gs.take i)).2
  have hc := code_le_weight G (rawRun G D hD s (gs.take i))
  have hsn : weight G s ≤ N := by omega
  have hgn : (gs.take i).length ≤ N := by omega
  have hrn : s.1.length ≤ N := by unfold weight at hsn; omega
  have hmult := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hrn) 1) hgn
  have hweight : weight G (rawRun G D hD s (gs.take i)) + 1 ≤ 3*(N+1)^2 := by nlinarith
  have hfinal := Nat.mul_le_mul_left (36+6*CliffordFiniteEncoding.codeBound (Pattern G)) hweight
  simp only [runBound,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one]
  change _ ≤ (108+18*CliffordFiniteEncoding.codeBound (Pattern G))*(N+1)^2
  nlinarith

theorem fp_rawRun : FP ((stateEncoding G).prod rawGateCodec.list) (stateEncoding G)
    (fun p => rawRun G D hD p.1 p.2) :=
  ListFoldMachines.fp_foldl rawGateCodec (stateEncoding G) (rawStep G D hD) (fp_rawStep G D hD)
    (runBound G) (fun s gs i _ => prefix_code G D hD s gs i)

theorem rawRun_physical {n : ℕ} (s : State G n) (C : Circuit G n) :
    rawRun G D hD (encodeState G s) (C.map gateRaw) =
      encodeState G (CliffordAnchorSemantics.run G D hD C s) := by
  induction C generalizing s with
  | nil => rfl
  | cons p ps ih =>
    change rawRun G D hD (rawStep G D hD (encodeState G s) (gateRaw p)) (ps.map gateRaw) = _
    rw [rawStep_physical,ih]
    rfl

def rawInitial (x : List Bool) : RawState G := (CliffordInitialTableau.initial x,x,[])

theorem fp_rawInitial : FP BitEncoding.bool.list (stateEncoding G) (rawInitial G) :=
  CliffordInitialTableau.fp_initial.pair ((fp_id BitEncoding.bool.list).pair
    (fp_const BitEncoding.bool.list (patternEncoding G).list []))

theorem rawInitial_physical {n : ℕ} (x : Bits n) :
    rawInitial G (List.ofFn x) = encodeState G (CliffordAnchorSemantics.initial G x) := by
  simp only [rawInitial,encodeState,CliffordAnchorSemantics.initial,CliffordInitialTableau.initial_physical]

def evaluateRaw (r : RawInstance) : RawState G := rawRun G D hD (rawInitial G r.2.2.1) r.2.1

theorem fp_evaluateRaw : FP rawInstanceCodec (stateEncoding G) (evaluateRaw G D hD) := by
  have hr := fp_snd BitEncoding.nat (rawGateCodec.list.prod (BitEncoding.bool.list.prod BitEncoding.bool.list))
  have hg := hr.comp (fp_fst rawGateCodec.list (BitEncoding.bool.list.prod BitEncoding.bool.list))
  have hx := (hr.comp (fp_snd rawGateCodec.list (BitEncoding.bool.list.prod BitEncoding.bool.list))).comp
    (fp_fst BitEncoding.bool.list BitEncoding.bool.list)
  exact ((hx.comp (fp_rawInitial G)).pair hg).comp (fp_rawRun G D hD)

theorem evaluateRaw_physical (i : Instance G) :
    evaluateRaw G D hD (instanceRaw i) = encodeState G
      (CliffordAnchorSemantics.run G D hD i.circuit (CliffordAnchorSemantics.initial G i.input)) := by
  rw [evaluateRaw,instanceRaw,rawInitial_physical,rawRun_physical]

end AmplitudeNorm.CliffordAnchorFold
